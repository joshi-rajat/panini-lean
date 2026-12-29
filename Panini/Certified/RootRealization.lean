import Panini.Certified.StemOptions

/-!
# The marked substitution at 2.4.54

We ask which replacements the general prescription contributes, including
the Kāśikā's second onset and the exclusions for avoidance, as and ana.
The latter are identified by the affixes asun and lyuṭ following Nyāsa.
We keep the marker ñ. In particular ṅ on the original cannot be copied
to force an unconditional middle ending after the substitution.

The later grant of retention specifically at liṭ belongs to 2.4.55.
The final vārttika discussed under 54 extends variable behaviour across
the substitution series in names and Vedic usage, including forms
under several *other* rules (Nyāsa, the examples beginning with anna).
That cross-rule override is separate. This model predicts the proposal
of 54 before that override, not which names and Vedic forms attest it.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.54.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.55.htm
-/

namespace Panini.Certified.RootRealization

open StemOptions (Verb Changed Act Site)

def actions (q : Verb) : List Act :=
  if q.division != .ardha || q.use == .avoidance then []
  else if ["asun","lyuṭ"].contains q.following then []
  else if q.root == "cakṣiṅ" then [.replace "khyāñ", .replace "kśāñ"]
  else []

def run (q : Verb) := q.site.check (actions q)

def Changes (q : Verb) :=
  q.root = "cakṣiṅ" ∧ q.division = .ardha ∧ q.use ≠ .avoidance ∧
  q.following ≠ "asun" ∧ q.following ≠ "lyuṭ" ∧
  (Changed q "khyāñ" ∨ Changed q "kśāñ")

private def cited : Verb :=
  {preverbs := ["ā"],root := "cakṣiṅ",following := "tumun",division := .ardha,
   phones := [],result := (.replace "khyāñ",["ā","khyāñ","tumun"])}

-- coverage: 2.4.54 | exactTell | Substitute the two marked variants for cakṣiṅ, preserving all surrounding material and enforcing the semantic and suffix exclusions.
-- reading: 2.4.54 | exactTell | Kāśikā with kś onset and Nyāsa's asun and lyuṭ identifications. Local proposal prior to liṭ retention and the wider variable override for names and Vedic uses. | Root identity, meaning, following technical suffix and division, preverbs, remaining context and marked output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.54.htm
theorem exactTell : RuleExact "2.4.54" run Changes := by
  refine ⟨?_,⟨cited,by decide⟩,⟨{cited with use := .avoidance},by decide⟩⟩
  intro q
  simp only [run,actions,Site.check,List.contains_iff_mem]
  split
  · rename_i h
    simp at h
    rcases h with h|h <;> simp [Changes,h]
  · rename_i h
    simp at h
    split
    · rename_i he
      simp at he
      rcases he with he|he <;> simp [Changes,he]
    · rename_i he
      simp at he
      split <;> rename_i hr <;> simp at hr
      · simp [Changes,h.1,h.2,he.1,he.2,hr,Site.realize,Verb.site,Changed,Prod.ext_iff]
      · simp [Changes,hr]

/-- On the common reading with khyāñ, 55 adds retention to the
main proposal without changing which material is preserved. -/
theorem perfect (q : Verb) (h : q.following = "liṭ") :
    StemOptions.perfectRun q = true ↔
      (run q = true ∧ q.result.1 = .replace "khyāñ") ∨
      (q.root = "cakṣiṅ" ∧ q.division = .ardha ∧ q.use ≠ .avoidance ∧
        StemOptions.Retained q.site) := by
  rw [StemOptions.exactPerfect.iff_spec,exactTell.iff_spec]
  simp [StemOptions.Perfect,Changes,h,Changed]
  constructor
  · rintro ⟨r,d,u,hc|k⟩
    · exact Or.inl ⟨⟨r,d,u,Or.inl hc⟩,hc.1⟩
    · exact Or.inr ⟨r,d,u,k⟩
  · rintro (⟨⟨r,d,u,c|c⟩,e⟩|⟨r,d,u,k⟩)
    · exact ⟨r,d,u,Or.inl c⟩
    · have bad := e.symm.trans c.1
      contradiction
    · exact ⟨r,d,u,Or.inr k⟩

theorem controls :
    run {cited with result := (.replace "kśāñ",["ā","kśāñ","tumun"])} = true ∧
    run {cited with result := (.replace "khyāñ",["khyāñ","tumun"])} = false ∧
    run {cited with following := "asun",result := (.replace "khyāñ",["ā","khyāñ","asun"])} = false ∧
    run {cited with following := "lyuṭ",result := (.replace "khyāñ",["ā","khyāñ","lyuṭ"])} = false := by decide

end Panini.Certified.RootRealization
