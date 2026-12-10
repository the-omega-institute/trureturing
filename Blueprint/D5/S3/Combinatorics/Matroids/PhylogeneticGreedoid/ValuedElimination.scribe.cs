using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid;

internal sealed class PhylogeneticValuedEliminationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ValuedElimination";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/grinbergliber2026phylogenetic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Integral echelon normalization and prefix-minor residue comparison.", "evidence-not-specified-by-formal-manifest"),
        H("Integral echelon normalization and prefix-minor residue comparison"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("phylogenetic-valuedelimination-prefix-mul"),
                DeclarationHandle.Create(Module + ".prefix_mul"), H("Leading block of a lower triangular product"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Left multiplication by a lower triangular matrix acts on an initial row prefix by its square leading block."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-valuedelimination-reduced-det-ne-zero-iff"),
                DeclarationHandle.Create(Module + ".reduced_det_ne_zero_iff"), H("Residue determinant survives at valuation one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a determinant over the valuation subring, the residue is nonzero exactly when the valuation of the determinant is one, assuming the residue map kills precisely elements of valuation strictly below one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-valuedelimination-reduced-prefix-minor-iff-of-echelon"),
                DeclarationHandle.Create(Module + ".reduced_prefix_minor_iff_of_echelon"), H("Residue recognizes maximal prefix valuation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For an integral echelon matrix obtained by a nonsingular lower triangular left factor, a reduced prefix minor is nonzero exactly when the original prefix minor has maximal multiplicative valuation among column embeddings of the given size. The pivot prefix has determinant one and the leading left block contributes the same nonzero factor to every minor."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-valuedelimination-exists-echelon"),
                DeclarationHandle.Create(Module + ".exists_echelon"), H("Integral row normalization"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For any invertible square matrix over a valued field, row-by-row pivoting at an entry of maximal multiplicative valuation yields integral entries, pivot entries one and zeros below the distinct pivot columns. The lower triangular left factor has nonzero diagonal."))),
                DescribeRole.Theorem))));
}
