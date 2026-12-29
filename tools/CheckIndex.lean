import Panini.TextLookup
import Panini.Certified.Opening

/-! If an invalid construction typechecks, the corresponding check fails. -/

open Panini CertificateIndex Certified.Opening

private def one : Block 0 1 1 :=
  leaf ⟨1,1,1⟩ 0 (by decide) (by decide) exactVr
private def two : Block 1 2 1 :=
  leaf ⟨1,1,2⟩ 1 (by decide) (by decide) exactGu

example : Block 0 2 2 := join one two (by decide)

private def sample := join one two (by decide)

example : (sample.lookup ⟨1,1,2⟩).map Entry.ref = some ⟨1,1,2⟩ := by rfl
example : sample.lookup ⟨1,1,3⟩ = none := by rfl
example : sample.lookup ⟨1,1,0⟩ = none := sample.lookup_invalid _ (by decide)
example : (TextLookup.withContext sample (TextLookup.pair ⟨1,1,2⟩)).map Entry.ref =
    some ⟨1,1,2⟩ := by rfl
example : TextLookup.withContext sample ("वृद्धिरादैच्", some "missing") = none := by rfl

example : True := by
  -- Reject a valid citation paired with the wrong grade theorem.
  fail_if_success
    have wrong := leaf ⟨1,1,1⟩ 0 (by decide) (by decide) exactGu
  -- Reject a rank chosen independently of its reference.
  fail_if_success
    have wrong := leaf ⟨1,1,1⟩ 1 (by decide) (by decide) exactVr
  -- Reject the same sūtra twice and reject the reversed interval.
  fail_if_success
    have wrong := join one one (by decide)
  fail_if_success
    have wrong := join two one (by decide)
  trivial
