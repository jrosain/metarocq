From Stdlib Require Import OrdersAlt MSetList MSetAVL MSetFacts MSetProperties MSetDecide FMapAVL.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils MRMSets MRFSets.
From MetaRocq.Common Require Import BasicAst config Levels.
From Stdlib Require Import ssreflect.

Local Open Scope nat_scope.
Local Open Scope string_scope2.

Implicit Types (cf : checker_flags).

Module Sort.
  Variant t := sProp | sSProp | sType | sVar (x : nat).
  Derive NoConfusion EqDec for t.

  Inductive lt : t -> t -> Prop :=
  | ltSPropProp : lt sSProp sProp
  | ltsPropType : lt sSProp sType
  | ltSPropVar {x} : lt sSProp (sVar x)
  | ltPropVar {x} : lt sProp (sVar x)
  | ltPropType  : lt sProp sType
  | ltVarVar {x y} : x < y -> lt (sVar x) (sVar y)
  | ltVarType {x} : lt (sVar x) sType.

  #[global] Instance lt_strorder : StrictOrder lt.
  Proof.
	constructor.
	- intros [] contra; inversion contra.
      eapply Nat.lt_irrefl; eauto.
	- intros [] [] []; cbn; intros; try easy; constructor.
      inversion H; inversion H0; subst.
      etransitivity; eauto.
  Qed.

  Definition lt_compat : Proper (eq ==> eq ==> iff) lt.
  Proof.
    intros x y e z t e'. hnf in * |- ; subst. reflexivity.
  Qed.

  Definition compare (s s' : t) : comparison :=
  match s, s' with
  | sSProp, sSProp => Eq
  | sSProp, _ => Lt
  | _, sSProp => Gt
  | sProp, sProp => Eq
  | sProp, _ => Lt
  | _, sProp => Gt
  | sVar x, sVar y => Nat.compare x y
  | sVar _, sType => Lt
  | sType, sVar _ => Gt
  | sType, sType => Eq
  end.

  Lemma compare_spec s s' : CompareSpec (eq s s') (lt s s') (lt s' s) (compare s s').
  Proof.
    destruct s, s'; cbn; try constructor; auto.
    all: try constructor.
    destruct (Nat.compare x x0) eqn:ecmp; constructor.
    - apply Nat.compare_eq in ecmp; by subst.
    - rewrite Nat.compare_lt_iff in ecmp; by constructor.
    - rewrite Nat.compare_gt_iff in ecmp; by constructor.
  Qed.

  Definition eqb (s s' : t) : bool :=
    match s, s' with
	| sProp, sProp
	| sSProp, sSProp
	| sType, sType => true
    | sVar x, sVar y => eqb x y
	| _, _ => false
	end.

  #[global, program] Instance reflect_eq_sort : ReflectEq t :=
    { eqb := eqb }.
  Next Obligation.
    destruct x, y; cbn; try (constructor; easy).
    destruct (eq_dec x x0).
    - subst; rewrite eqb_refl; by constructor.
    - have hn := n; rewrite -neqb in n.
      apply ssrbool.negbTE in n; rewrite n; constructor.
      intro e; apply hn; injection e => -> //.
  Qed.
End Sort.

Notation sProp := Sort.sProp.
Notation sSProp := Sort.sSProp.
Notation sType := Sort.sType.
Notation sVar := Sort.sVar.

Module Sort_.
  Definition t := Sort.t.
  Definition lt := Sort.lt.
  Definition eq (s s' : t) := s = s'.
  Definition compare := Sort.compare.
  Definition eq_equiv : Equivalence eq := ltac:(tc).
  Definition lt_strorder := Sort.lt_strorder.
  Definition lt_compat := Sort.lt_compat.
  Definition compare_spec := Sort.compare_spec.
  Definition eq_dec : EqDec t := ltac:(tc).
End Sort_.

Module SortSet := MSetAVL.Make Sort_.
Module SortSetFact := WFactsOn Sort_ SortSet.
Module SortSetOrdProp := MSetProperties.OrdProperties SortSet.
Module SortSetProp := SortSetOrdProp.P.
Module SortSetDecide := SortSetProp.Dec.
Module SortSetExtraOrdProp := MSets.ExtraOrdProperties SortSet SortSetOrdProp.
Module SortSetExtraDecide := MSetAVL.Decide Sort_ SortSet.

Module SortInstance.
  Definition t := list Sort.t.

  Definition empty : t := [].
  Definition is_empty (i : t) : bool :=
    match i with
    | [] => true
    | _ => false
    end.

  Definition eqb (i j : t) :=
    forallb2 Sort.eqb i j.
End SortInstance.
