import Mathlib

/- The finite game is defined by backward induction on the unlabelled vertices.
   A and B hold the vertices labelled 0 and 1, respectively. -/
def KropMittalWigalTreePath.free {n : Nat} (A B : Finset (Fin n)) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)) \ (A ∪ B)

def KropMittalWigalTreePath.e1 {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) : Nat :=
  ((G.edgeFinset).filter (fun e => ∃ u ∈ e, ∃ v ∈ e, u ∈ A ∧ v ∉ A)).card

def KropMittalWigalTreePath.e0 {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) : Nat :=
  G.edgeFinset.card - KropMittalWigalTreePath.e1 G A

def KropMittalWigalTreePath.discrepancy {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) : Nat :=
  Int.natAbs ((KropMittalWigalTreePath.e1 G A : Int) - KropMittalWigalTreePath.e0 G A)

private lemma KropMittalWigalTreePath.free_insert_eq_erase {n : Nat} {A B : Finset (Fin n)} {v : Fin n}
    : KropMittalWigalTreePath.free (insert v A) B = (KropMittalWigalTreePath.free A B).erase v := by
  simp only [KropMittalWigalTreePath.free, Finset.insert_union, Finset.sdiff_insert]

def KropMittalWigalTreePath.gameValue {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) : Nat :=
  if h : KropMittalWigalTreePath.free A B = ∅ then KropMittalWigalTreePath.discrepancy G A
  else if A.card = B.card then
    let U := KropMittalWigalTreePath.free A B
    (U.attach.image (fun v => gameValue G (insert v.1 A) B)).min'
      (Finset.image_nonempty.mpr (Finset.Nonempty.attach
        (Finset.nonempty_iff_ne_empty.mpr (by simpa [U] using h))))
  else
    let U := KropMittalWigalTreePath.free A B
    (U.attach.image (fun v => gameValue G A (insert v.1 B))).max'
      (Finset.image_nonempty.mpr (Finset.Nonempty.attach
        (Finset.nonempty_iff_ne_empty.mpr (by simpa [U] using h))))
termination_by (KropMittalWigalTreePath.free A B).card
decreasing_by
  next =>
    have hcard : (KropMittalWigalTreePath.free (insert v.1 A) B).card < (KropMittalWigalTreePath.free A B).card := by
      rw [KropMittalWigalTreePath.free_insert_eq_erase]
      exact Finset.card_erase_lt_of_mem v.2
    exact hcard
  next =>
    have hcard : (KropMittalWigalTreePath.free A (insert v.1 B)).card < (KropMittalWigalTreePath.free A B).card := by
      rw [show KropMittalWigalTreePath.free A (insert v.1 B) = (KropMittalWigalTreePath.free A B).erase v.1 by
        ext x
        by_cases hx : x = v.1 <;> simp [KropMittalWigalTreePath.free, hx]]
      exact Finset.card_erase_lt_of_mem v.2
    exact hcard

def KropMittalWigalTreePath.cg {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Nat :=
  KropMittalWigalTreePath.gameValue G ∅ ∅

/-- Krop, Mittal, and Wigal, Conjecture 3.2 (arXiv:2403.18060v1, p. 9). -/
def wishpool_target_prop : Prop :=
  ∀ (n : Nat) (T : SimpleGraph (Fin n))
    [dT : DecidableRel T.Adj]
    [dP : DecidableRel (SimpleGraph.pathGraph n).Adj],
    T.IsTree →
      @KropMittalWigalTreePath.cg n T dT ≤ @KropMittalWigalTreePath.cg n (SimpleGraph.pathGraph n) dP
