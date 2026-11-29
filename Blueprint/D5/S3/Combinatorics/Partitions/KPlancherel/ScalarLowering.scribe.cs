using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class ScalarLoweringDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Moving a constant-width block up one row interval preserves the signed value after the corresponding adjacent transfers.", H("ScalarLowering"), Blocks(
            Paragraph(Text("Moving a constant-width block up one row interval preserves the signed value after the corresponding adjacent transfers.")),
            Describe.Lean(DescribeId.Create("scalarlowering-weightroots-lower"),
                DeclarationHandle.Create(Module + ".weightRoots_lower"), H("weightRoots_lower"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem weightRoots_lower {n : ℕ} (v : Fin n → ℤ) (i : Fin n) (hi : v i ≤ k) (d : Fin n) (hd : (d.val : ℤ) = i.val + (k : ℤ) + 1 - v i) : (i, d) ∈ weightRoots k (v - Pi.single i 1) ∧ (weightRoots k (v - Pi.single i 1)).erase (i, d) = weightRoots k v"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarlowering-weightroots-lower-of-outside"),
                DeclarationHandle.Create(Module + ".weightRoots_lower_of_outside"), H("weightRoots_lower_of_outside"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem weightRoots_lower_of_outside {n : ℕ} (v : Fin n → ℤ) (i : Fin n) (hd : (n : ℤ) ≤ i.val + (k : ℤ) + 1 - v i) : weightRoots k (v - Pi.single i 1) = weightRoots k v"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarlowering-transferinterval"),
                DeclarationHandle.Create(Module + ".transferInterval"), H("transferInterval"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def transferInterval {n : ℕ} (v : Fin n → ℤ) (c b t : ℕ) (i : Fin n) : ℤ"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scalarlowering-sum-transferinterval"),
                DeclarationHandle.Create(Module + ".sum_transferInterval"), H("sum_transferInterval"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem sum_transferInterval {n : ℕ} (v : Fin n → ℤ) (c b : Fin n) (h : ℕ) (hc : c.val + h ≤ n) (hb : b.val + h ≤ n) : ∑ i, transferInterval v c.val b.val h i = ∑ i, v i"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarlowering-boundedweight-add-interval"),
                DeclarationHandle.Create(Module + ".boundedWeight_add_interval"), H("boundedWeight_add_interval"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem boundedWeight_add_interval {n : ℕ} {v : Fin n → ℤ} (hv : boundedWeight k v) (c : Fin n) (h : ℕ) (hk : v c < k) (hstart : ∀ i, i < c → v c < v i) : boundedWeight k (fun i => v i + if c.val ≤ i.val ∧ i.val < c.val + h then 1 else 0)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarlowering-boundedweight-sub-interval"),
                DeclarationHandle.Create(Module + ".boundedWeight_sub_interval"), H("boundedWeight_sub_interval"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem boundedWeight_sub_interval {n : ℕ} {v : Fin n → ℤ} (hv : boundedWeight k v) (z : Fin n) (h : ℕ) (hpos : ∀ i : Fin n, z.val ≤ i.val → i.val < z.val + h → 0 < v i) (hend : ∀ i j : Fin n, z.val ≤ i.val → i.val < z.val + h → z.val + h ≤ j.val → v j < v i) : boundedWeight k (fun i => v i - if z.val ≤ i.val ∧ i.val < z.val + h then 1 else 0)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarlowering-coverweight-values"),
                DeclarationHandle.Create(Module + ".coverWeight_values"), H("coverWeight_values"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem coverWeight_values {n : ℕ} (v : Fin n → ℤ) (z b c : Fin n) (hb : b.val = z.val + 1) (h : ℕ) : transferInterval (v - Pi.single z 1) c.val b.val h = fun i => v i + (if c.val ≤ i.val ∧ i.val < c.val + h then 1 else 0) - (if z.val ≤ i.val ∧ i.val < z.val + (h + 1) then 1 else 0)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarlowering-coverweight-bounded"),
                DeclarationHandle.Create(Module + ".coverWeight_bounded"), H("coverWeight_bounded"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem coverWeight_bounded {n : ℕ} {v : Fin n → ℤ} (hv : boundedWeight k v) (z b c : Fin n) (hb : b.val = z.val + 1) (h : ℕ) (hsep : c.val + h ≤ z.val) (hc : v c < k) (hstart : ∀ i, i < c → v c < v i) (hpos : ∀ i : Fin n, z.val ≤ i.val → i.val < z.val + (h + 1) → 0 < v i) (hend : ∀ i j : Fin n, z.val ≤ i.val → i.val < z.val + (h + 1) → z.val + (h + 1) ≤ j.val → v j < v i) : boundedWeight k (transferInterval (v - Pi.single z 1) c.val b.val h)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarlowering-transferinterval-self"),
                DeclarationHandle.Create(Module + ".transferInterval_self"), H("transferInterval_self"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem transferInterval_self {n : ℕ} (v : Fin n → ℤ) (b h : ℕ) : transferInterval v b b h = v"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarlowering-weightvalue-cover-step"),
                DeclarationHandle.Create(Module + ".weightValue_cover_step"), H("weightValue_cover_step"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem weightValue_cover_step {n : ℕ} {v : Fin n → ℤ} (hv : boundedWeight k v) (z b a s c : Fin n) (h : ℕ) (hb : b.val = z.val + 1) (hs : s.val = a.val + 1) (hsep : c.val + h < s.val) (hsize : s.val + h ≤ n) (hlower : s = b ∨ s.val + h ≤ z.val) (heq : v a = v s) (hsbound : s ≠ b → v s < k) (hleft : ∀ i : Fin n, c.val ≤ i.val → i.val < c.val + h → v i = v c) (hright : ∀ i : Fin n, s.val ≤ i.val → i.val < s.val + h → v i = v s) (hcut : (s.val : ℤ) + v c = c.val + (k : ℤ) + 1) : weightValue k (transferInterval (v - Pi.single z 1) s.val b.val h) = weightValue k (transferInterval (v - Pi.single z 1) c.val b.val h)"))), DescribeRole.Theorem)), []));
}
