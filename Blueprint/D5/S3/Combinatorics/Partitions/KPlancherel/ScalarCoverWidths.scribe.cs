using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class ScalarCoverWidthsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Maximizing the width of the transfer forces constant intervals and produces the terminal boundary conditions for the scalar straightening.", H("ScalarCoverWidths"), Blocks(
            Paragraph(Text("Maximizing the width of the transfer forces constant intervals and produces the terminal boundary conditions for the scalar straightening.")),
            Describe.Lean(DescribeId.Create("scalarcoverwidths-constantrows"),
                DeclarationHandle.Create(Module + ".ConstantRows"), H("ConstantRows"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def ConstantRows {n : ℕ} (v : Fin n → ℤ) (a : Fin n) (h : ℕ) : Prop"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scalarcoverwidths-of-eq-before"),
                DeclarationHandle.Create(Module + ".of_eq_before"), H("of_eq_before"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem ExitColumns.of_eq_before {n : ℕ} {C C' : Fin n → ℤ} (c : Fin n) (p : Fin n × Fin n) (ps : List (Fin n × Fin n)) (ho : (p :: ps).Pairwise (fun p q => q.2 < p.1)) (hadj : ∀ q ∈ p :: ps, q.2.val = q.1.val + 1) (he : ∀ i, i < p.1 → C' i = C i) (hx : ExitColumns C c (p :: ps)) : ExitColumns C' c (p :: ps)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarcoverwidths-weightvalue-eq-cover-on-exit"),
                DeclarationHandle.Create(Module + ".weightValue_eq_cover_on_exit"), H("weightValue_eq_cover_on_exit"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem weightValue_eq_cover_on_exit {n : ℕ} {v : Fin n → ℤ} (hv : boundedWeight k v) (z b c : Fin n) (ps : List (Fin n × Fin n)) (h : ℕ) (hb : b.val = z.val + 1) (heq : v z = v b) (hpos : 0 < h) (hfit : b.val + h ≤ n) (hbase : ConstantRows v b h) (ho : ((z, b) :: ps).Pairwise (fun p q => q.2 < p.1)) (ha : ∀ p ∈ (z, b) :: ps, p.2.val = p.1.val + 1) (hrows : ∀ p ∈ ps, p.2.val + h ≤ z.val ∧ ConstantRows v p.1 (h + 1)) (hsrc : c.val + h ≤ z.val) (hc : ConstantRows v c h) (hx : ExitColumns (fun i => (i.val : ℤ) + k + 1 - v i) c ((z, b) :: ps)) : (weightValue k (v - Pi.single z 1) = weightValue k (transferInterval (v - Pi.single z 1) c.val b.val h)) ∧ ∀ q ∈ (z, b) :: ps, c.val + h ≤ q.1.val"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarcoverwidths-coverwidth"),
                DeclarationHandle.Create(Module + ".CoverWidth"), H("CoverWidth"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("structure CoverWidth {n : ℕ} (v : Fin n → ℤ) (z b c : Fin n) (ps : List (Fin n × Fin n)) (h : ℕ) : Prop"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scalarcoverwidths-source-raise"),
                DeclarationHandle.Create(Module + ".source_raise"), H("source_raise"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem ExitColumns.source_raise {n : ℕ} {v : Fin n → ℤ} (hv : boundedWeight k v) (c : Fin n) (p : Fin n × Fin n) (ps : List (Fin n × Fin n)) (ha : ∀ q ∈ p :: ps, q.2.val = q.1.val + 1) (hx : ExitColumns (fun i => (i.val : ℤ) + k + 1 - v i) c (p :: ps)) : v c < k ∧ ∀ i, i < c → v c < v i"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarcoverwidths-max-coverwidth"),
                DeclarationHandle.Create(Module + ".max_coverWidth"), H("max_coverWidth"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem max_coverWidth {n : ℕ} (v : Fin n → ℤ) (z b c : Fin n) (ps : List (Fin n × Fin n)) (ho : ((z, b) :: ps).Pairwise (fun p q => q.2 < p.1)) (ha : ∀ p ∈ (z, b) :: ps, p.2.val = p.1.val + 1) (hx : ExitColumns (fun i => (i.val : ℤ) + k + 1 - v i) c ((z, b) :: ps)) : ∃ h, CoverWidth v z b c ps h ∧ ¬ CoverWidth v z b c ps (h + 1)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarcoverwidths-evalfiniteroots-lower-nonnegative"),
                DeclarationHandle.Create(Module + ".evalFiniteRoots_lower_nonnegative"), H("evalFiniteRoots_lower_nonnegative"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem evalFiniteRoots_lower_nonnegative {n : ℕ} (v : Fin n → ℤ) (hw : ∀ i, v i ≤ k) (hs : ∀ i, 0 ≤ weightValue k (v - Pi.single i 1)) (i : Fin n) : weightValue k (v - Pi.single i 1) ≤ evalFiniteRoots reciprocalFactorial (weightRoots k v) (v - Pi.single i 1)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarcoverwidths-evalfiniteroots-zero-of-negative-suffix"),
                DeclarationHandle.Create(Module + ".evalFiniteRoots_zero_of_negative_suffix"), H("evalFiniteRoots_zero_of_negative_suffix"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem evalFiniteRoots_zero_of_negative_suffix {n : ℕ} {E : Finset (Fin n × Fin n)} (hE : ∀ p ∈ E, p.1 < p.2) (v : Fin n → ℤ) (i : Fin n) (hv : ∑ j ∈ (Finset.univ.filter fun j => i ≤ j), v j < 0) : evalFiniteRoots reciprocalFactorial E v = 0"))), DescribeRole.Theorem)), []));
}
