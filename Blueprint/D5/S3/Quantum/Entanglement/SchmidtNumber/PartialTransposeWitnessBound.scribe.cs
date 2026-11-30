using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.SchmidtNumber;

internal sealed class PartialTransposeWitnessBoundDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Entropy/gao2026thermalloss");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite-dimensional witness estimates for Schmidt-number constraints.",
        H("Partial-transpose witness bounds"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("schmidt-number-partial-transpose-witness"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Entanglement/SchmidtNumber/PartialTransposeWitnessBound."
                    + "schmidtNumberLE_partialTranspose_witness_bound"),
                H("Witness bound from a partial-transpose spectral interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Let a bipartite state on two finite spaces of equal dimension have Schmidt "
                    + "number at most r. If the partial transpose of a witness lies between "
                    + "aI and bI in Loewner order, its expectation in the state is at most "
                    + "b + (b − a)(r − 1)/2. The proof factors the partial transpose of a pure "
                    + "projector by the swap permutation, bounds its negative spectral mass "
                    + "by the Schmidt rank, then takes a convex average."))),
                DescribeRole.Theorem))));
}
