using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix.Toeplitz;

internal sealed class ReciprocalModeAlgebraDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The distant pencil over the function field.",
        H("The distant pencil over the function field"),
        Blocks(Describe.Lean(
            DescribeId.Create("irreducible-distantfactor-ratfunc"),
            DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/Toeplitz/ReciprocalModeAlgebra.irreducible_distantFactor_ratFunc"),
            H("The distant pencil over the function field"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LinearAlgebra/alekseyevkhomovsky2026structuredrecurrences")),
            Blocks(Paragraph(Text("The parameter appears linearly with coprime polynomial coefficients. Swapping the variables and applying Gauss's lemma proves irreducibility. The Laurent realization has one root of valuation one, its reciprocal of valuation minus one, and all other roots of valuation zero."))),
            DescribeRole.Theorem))));
}
