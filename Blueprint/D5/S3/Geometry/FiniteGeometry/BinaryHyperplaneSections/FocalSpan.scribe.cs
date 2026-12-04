using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections;

internal sealed class BinarySectionFocalSpanDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/FocalSpan.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/kurz2026alphapoints");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The rank and dimension of the focal span.",
        H("The rank and dimension of the focal span"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("focalspan-card-foci-le-rank-top"), DeclarationHandle.Create(Prefix + "card_foci_le_rank_top"),
                H("Card foci le rank top"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Under the focal orthogonality hypothesis, the number of foci is at most two raised to the rank of the form on the ambient space."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalspan-focal-form-rank-four"), DeclarationHandle.Create(Prefix + "focal_form_rank_four"),
                H("Focal form rank four"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If at least 22 foci exist and all lie in a five-dimensional subspace, an alternating form on that subspace that realizes focal orthogonality has rank four and a one-dimensional kernel."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalspan-dim-restrict-ker-le-one-of-not-alt-zero"), DeclarationHandle.Create(Prefix + "dim_restrict_ker_le_one_of_not_alt_zero"),
                H("Dim restrict ker le one of not alt zero"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A nonzero alternating form on a three-dimensional space has radical dimension at most one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalspan-focus-of-large-proper-span"), DeclarationHandle.Create(Prefix + "focus_of_large_proper_span"),
                H("Focus of large proper span"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A proper focal span containing at least 22 foci is a beta-flat."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalspan-bound42-of-41-spanning-and-22-focus-flat"), DeclarationHandle.Create(Prefix + "bound42_of_41_spanning_and_22_focus_flat"),
                H("Bound42 of 41 spanning and 22 focus flat"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The general bound follows from the bound of 41, the spanning case and exclusion of exactly 22 foci when their span is a beta-flat."))),
                DescribeRole.Theorem))));
}
