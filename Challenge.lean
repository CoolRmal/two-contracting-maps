module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Perfect

public section

namespace TwoContractingMaps

/-- Two injective Borel maps cover a perfect compact metric space disjointly,
and the diameters of the images of all long compositions tend uniformly to zero. -/
theorem two_contracting_maps (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (hX : Perfect (Set.univ : Set X)) :
    ∃ f : Bool → X → X, (∀ b, Measurable (f b)) ∧ (∀ b, Function.Injective (f b)) ∧
      Disjoint (Set.range (f false)) (Set.range (f true)) ∧
      Set.range (f false) ∪ Set.range (f true) = Set.univ ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ w : List Bool, N ≤ w.length →
        Metric.diam (Set.range (fun x : X => w.foldr f x)) < ε := by
  sorry

end TwoContractingMaps
