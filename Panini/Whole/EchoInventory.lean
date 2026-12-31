import Panini.Whole.EchoReader

/-!
# Recovering vowel sequences

The spelling can have distinct phone parses. The two tracks report
the vowel at every position, including an ending whose underlying
quantity can be masked by later protraction.
-/

namespace Panini.Whole.Echo
open Batch Certified WordEndings Grammar.Phonemes
open B063 (Count)
open Pluta (Beat line note pitches flags)

def stock (c : String) (n : Count) :=
  let ps := (readSLP? (c ++ (Address.last n).body)).getD []
  (ps.filterMap asVowel?).map Pluta.vowel

theorem site_vowels (ps : B163.Stem) :
    (Pluta.sites ps).map (fun x => Pluta.vowel x.nucleus) =
      (ps.filterMap asVowel?).map Pluta.vowel := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases e : asVowel? p <;> simp [Pluta.sites,List.filterMap_cons,e,ih]

theorem vowels {x : Address.Input} {h : WordPath} {p : B183.Contour} {xs : List Beat}
    (a : Pluta.Scan x h p xs) :
    (line xs).map Nucleus.vowel = stock x.code h.affix.num := by
  obtain ⟨ps,e,j,_⟩ := a
  have k : readSLP? (x.code ++ (Address.last h.affix.num).body) = some ps :=
    (readSLP_iff ..).mpr e
  rw [stock,k]
  have t := congrArg (List.map (fun y : Pluta.Site => Pluta.vowel y.nucleus)) j
  rw [site_vowels] at t
  simpa [line,Function.comp_def,note] using t

theorem noChange (s : Tone) (xs : List Beat) (u : xs ≠ []) :
    (raised s xs).map Nucleus.vowel = (line xs).map Nucleus.vowel := by
  obtain ⟨a,x,rfl⟩ := Pluta.terminal u
  simp [at_end,line,prolong,rise]

theorem kept {q : Request} {h : WordPath} {p : Pair} {t : Tracks}
    (b : Aligned q h p t) {o : Spoken}
    (e : o ∈ options (threatens q) t) :
    o.1.map Nucleus.vowel = stock q.noun.code h.affix.num ∧
    o.2.map Nucleus.vowel = stock q.noun.code h.affix.num := by
  obtain ⟨_,u,v⟩ := common b
  cases k : threatens q <;> simp [options,k] at e <;> rcases e with rfl|rfl <;>
    simp only [firstHigh,otherHigh,unchanged,firstFall,noChange _ _ u,noChange _ _ v,
      vowels b.1,vowels b.2,and_self]

theorem flags_low (xs : List Beat) :
    flags (line xs) = List.replicate xs.length false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change false :: flags (line xs) = _
    simp [ih,List.replicate_succ]

theorem same_line {xs ys : List Beat}
    (v : (line xs).map Nucleus.vowel = (line ys).map Nucleus.vowel)
    (p : xs.map Beat.pitch = ys.map Beat.pitch) : line xs = line ys := by
  have k : xs.length = ys.length := by simpa using congrArg List.length p
  exact Pluta.line_eq v (by rw [flags_low,flags_low,k]) (by rw [original,original,p])

theorem same_options {q r : Request} {h j : WordPath} {w : String}
    {p s : Pair} {t z : Tracks}
    (a : Double q h w p) (b : Aligned q h p t)
    (c : Double r j w s) (d : Aligned r j s z)
    (g : stock q.noun.code h.affix.num = stock r.noun.code j.affix.num)
    (u : threatens q = threatens r) :
    options (threatens q) t = options (threatens r) z := by
  obtain ⟨l,m⟩ := parallel a b
  obtain ⟨x,y⟩ := parallel c d
  have i := (vowels b.1).trans (g.trans (vowels d.1).symm)
  have k := (vowels b.2).trans (g.trans (vowels d.2).symm)
  have len : t.1.length = z.1.length := by
    simpa [line] using congrArg List.length i
  have eq : B132.nuclei q.noun.code = B132.nuclei r.noun.code := by
    have f := congrArg List.length l
    have j := congrArg List.length x
    simp only [List.length_map,List.length_cons,List.length_replicate] at f j
    omega
  have rx := same_line i (by rw [l,x,eq])
  have ry := same_line k (by rw [m,y,eq])
  simp only [options,u,firstHigh,otherHigh,firstFall,unchanged,raised,rx,ry]

end Panini.Whole.Echo
