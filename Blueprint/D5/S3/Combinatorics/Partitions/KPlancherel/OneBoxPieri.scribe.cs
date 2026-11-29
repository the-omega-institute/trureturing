using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class OneBoxPieriDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/OneBoxPieri";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/FiniteGroups/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The one-box identity ranges over all raw weak-cover targets of the lifted reduced shape. The projected-cover equivalence retains its column and the cyclic predecessor label.", H("OneBoxPieri"), Blocks(
            Paragraph(Text("The one-box identity ranges over all raw weak-cover targets of the lifted reduced shape. The projected-cover equivalence retains its column and the cyclic predecessor label.")),
            Describe.Lean(DescribeId.Create("oneboxpieri-sourcepolynomial-oneboxpieri"),
                DeclarationHandle.Create(Module + ".sourcePolynomial_oneBoxPieri"), H("sourcePolynomial_oneBoxPieri"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem sourcePolynomial_oneBoxPieri {k : ℕ} (hk : 0 < k) (r : Reduced k) : let m := liftReduced r let σ := Fin (degree m + 1) MvPolynomial.hsymm σ ℚ 1 * sourcePolynomial σ m = ∑ n ∈ weakCoverTargets m, sourcePolynomial σ n"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("oneboxpieri-projectedcolumns-iff-labelledmove"),
                DeclarationHandle.Create(Module + ".projectedColumns_iff_labelledMove"), H("projectedColumns_iff_labelledMove"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem projectedColumns_iff_labelledMove (m μ : Reduced k) (i : Fin k) : i ∈ projectedColumns m μ ↔ LabelledMove (reducedCycle m) (reducedCycle μ) i.castSucc ((reducedCycle m).symm i.castSucc)"))), DescribeRole.Theorem)), []));
}
