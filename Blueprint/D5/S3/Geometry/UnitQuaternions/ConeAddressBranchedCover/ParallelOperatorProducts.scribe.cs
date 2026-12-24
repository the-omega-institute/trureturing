using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class ParallelOperatorProductsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/ParallelOperatorProducts";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/omegainstitute2026paralleladdressproducts");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Parallel address operators in eight orbit coordinates",
        H("Parallel address operators in eight orbit coordinates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("parallel-address-basis-and-multiplication"),
                DeclarationHandle.Create(Owner + ".orbit_basis_with_multiplication"),
                H("The eight literal orbit sums and their multiplication"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The eight tensor products of side matrix units with the corner identity or the corner-change matrix form a basis. The multiplication coefficients of any two parallel operators are the ordinary products of their side blocks, with coefficients three and two from the corner-change square."))),
                DescribeRole.Theorem))));
}
