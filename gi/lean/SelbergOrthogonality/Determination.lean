module

public import SelbergOrthogonality.FixedScale

@[expose] public section

/-! # Specifying the functions and the two primitive factors together -/

noncomputable section
namespace Selberg.LargeScale

/-- The four entries are the scale, the two sign choices, P and Q. -/
abbrev Data := ℕ × (ℤˣ → Coeff) × Coeff × Coeff

def Determines (t : Data) : Prop :=
  IsLeast {L | Ready L} t.1 ∧ SignSolutions t.1 t.2.1 ∧
    ∃ hf : LargeSums t.2.1, Selection.Specifies (Selection.data_of_sums hf) t.2.2.1 t.2.2.2

theorem Determines.unique {t u : Data} (ht : Determines t) (hu : Determines u) : t = u := by
  rcases t with ⟨L,F,z⟩
  rcases u with ⟨M,G,v⟩
  obtain ⟨hl,hf,hF,hz⟩ := ht
  obtain ⟨hm,hg,hG,hv⟩ := hu
  have he : L = M := hl.unique hm
  subst M
  have hL : Ready L := hl.1
  have he' : F = G := hL.signs_unique.unique hf hg
  subst G
  have h' : z = v := (Selection.specified_unique (Selection.data_of_sums hF)).unique hz hv
  rw [h']

theorem determines_unique (h : PrimeError) : ∃! t, Determines t := by
  have hL : Ready (scale h) := (scale_least h).1
  obtain ⟨F,hF⟩ := hL.signs_unique.exists
  have e := hF.examples h hL
  obtain ⟨z,hz⟩ := (Selection.specified_unique (Selection.data_of_sums e.sums)).exists
  have ht : Determines (scale h,F,z) := ⟨scale_least h,hF,e.sums,hz⟩
  exact ⟨_,ht,fun _ h' => h'.unique ht⟩

theorem Determines.properties (h : PrimeError) {t : Data} (ht : Determines t) :
    ∃ e : Examples t.1 t.2.1,
      Selection.Distinguished (Selection.data_of_sums e.sums) t.2.2.1 t.2.2.2 := by
  obtain ⟨hl,hf,hF,hz⟩ := ht
  have e := hf.examples h hl.1
  obtain ⟨hp,hq⟩ := (Selection.specifies_iff (Selection.data_of_sums hF) _ _).mp hz
  exact ⟨e,by rw [hp,hq]; exact Selection.distinguished _⟩

end Selberg.LargeScale
