-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.Geometry.Permutohedra.OlairezStabilizer

open scoped BigOperators

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  letI : NeZero n := ⟨by omega⟩
  change
    affineSpan ℝ (OlairezQ62.Q n) = OlairezQ62.sourcePlane n ∧
    (∀ x : OlairezQ62.Coordinates n,
      x ∈ OlairezQ62.sourcePlane n ↔ ∑ i, x i = (n : ℝ) * ((n : ℝ) + 1) / 2) ∧
    (∃ E : (Equiv.Perm (OlairezQ62.PaperLabels n) × OlairezQ62.Signs) ≃*
        OlairezQ62.affineStabilizer (OlairezQ62.sourceHull n),
      (∀ (g : Equiv.Perm (OlairezQ62.PaperLabels n) × OlairezQ62.Signs)
          (a : OlairezQ62.PaperLabels n),
        ∃ x y : OlairezQ62.sourcePlane n,
          x.val = OlairezQ62.r (a.val : ZMod n) ∧
          y.val = OlairezQ62.f (a.val : ZMod n) ∧
          ((E g).val x).val = OlairezQ62.center n +
            OlairezQ62.signScalar g.2 • (OlairezQ62.r ((g.1 a).val : ZMod n) - OlairezQ62.center n) ∧
          ((E g).val y).val = OlairezQ62.center n +
            OlairezQ62.signScalar g.2 • (OlairezQ62.f ((g.1 a).val : ZMod n) - OlairezQ62.center n)) ∧
      (∀ x : OlairezQ62.sourcePlane n,
        ((E (1, OlairezQ62.negativeSign)).val x).val = (2 : ℝ) • OlairezQ62.center n - x.val)) ∧
    (∀ T : OlairezQ62.affineStabilizer (OlairezQ62.sourceHull n),
      T.val (OlairezQ62.sourceCenter n) = OlairezQ62.sourceCenter n) ∧
    Nat.card (OlairezQ62.affineStabilizer (OlairezQ62.sourceHull n)) = 2 * Nat.factorial n
  obtain ⟨hspan, hplane, hvertices, haction, _, _, hcenter, _, hflip, hcard⟩ :=
    OlairezQ62.result n hn
  refine ⟨hspan, hplane, ⟨OlairezQ62.sourceStabilizerEquiv hn, ?_, hflip⟩, hcenter, hcard⟩
  intro g a
  refine ⟨OlairezQ62.sourceR a, OlairezQ62.sourceF a, (hvertices a).1, (hvertices a).2, ?_, ?_⟩
  · simpa only [(hvertices (g.1 a)).1] using (haction g a).1
  · simpa only [(hvertices (g.1 a)).2] using (haction g a).2
