module

public import TwoContractingMaps.Extension
public import TwoContractingMaps.Selection

public section

open Function Set

namespace TwoContractingMaps

theorem exists_coding (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (hX : Perfect (univ : Set X)) :
    Nonempty (Coding X) := by
  obtain ⟨q,hq,honto⟩ := exists_nat_bool_continuous_surjective_of_compact X
  obtain ⟨r,hr,hqr⟩ := section_of_surj q hq honto
  have closed := (isCompact_range continuous_stretch).isClosed
  have hd : Continuous readBits := continuous_pi fun _ => continuous_apply _
  obtain ⟨π,hπ,heq,hi⟩ := extend_injective hX closed (range_nonempty stretch)
    (q ∘ readBits) (hq.comp hd)
  let s := fun n x => stretch (tag n (r x))
  refine select_classes closed π hπ hi s
    (fun n => continuous_stretch.measurable.comp ((continuous_tag n).measurable.comp hr)) ?_ ?_ ?_
  · intro n x
    unfold s
    rw [heq (mem_range_self _),comp_apply,read_tag,hqr]
  · rintro _ ⟨a,rfl⟩ n x h
    exact congrArg stretch (recover h)
  · intro n m x y h
    exact tag_eq (recover h)

/-- Two injective Borel maps cover a perfect compact metric space disjointly,
and the diameters of the images of all long compositions tend uniformly to zero. -/
theorem two_contracting_maps (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (hX : Perfect (Set.univ : Set X)) :
    ∃ f : Bool → X → X, (∀ b, Measurable (f b)) ∧ (∀ b, Function.Injective (f b)) ∧
      Disjoint (Set.range (f false)) (Set.range (f true)) ∧
      Set.range (f false) ∪ Set.range (f true) = Set.univ ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ w : List Bool, N ≤ w.length →
        Metric.diam (Set.range (fun x : X => w.foldr f x)) < ε := by
  obtain ⟨c⟩ := exists_coding X hX
  exact ⟨c.act,c.measurable_act,c.injective_act,c.disjoint_act,c.cover_act,c.shrink⟩

end TwoContractingMaps
