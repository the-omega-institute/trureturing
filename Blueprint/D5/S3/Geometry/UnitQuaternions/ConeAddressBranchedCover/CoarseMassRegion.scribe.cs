using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class CoarseMassRegionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact region of the three side totals from the six address probabilities",
        H("Coarse side probabilities of an address state"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("coarse-side-region"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CoarseMassRegion.coarse_region_iff"),
                H("The coarse probability region"),
                StatementSource.FromAuthor(Disp(new Formula.Logic(
                    Call("attainable", DefinitionDsl.Id("x"), DefinitionDsl.Id("y"), DefinitionDsl.Id("z")),
                    FormulaLogicOperator.Iff,
                    Call("normalizedCoarseRegion", DefinitionDsl.Id("x"), DefinitionDsl.Id("y"), DefinitionDsl.Id("z"))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Both orientations contribute to the cross-side total. A positive semidefinite "
                    + "density factors into Gram rows, and the Hilbert–Schmidt Cauchy inequality gives "
                    + "the cross-side bound. Every nonnegative normalized triple satisfying the bound "
                    + "is realized on one corner per side by a two-by-two positive semidefinite matrix "
                    + "rescaled to trace one. Here normalizedCoarseRegion requires x, y and z to be nonnegative, their sum to be one, and z squared to be at most 4xy. [Original derivation](https://github.com/the-omega-institute/trureturing-books/issues/7351#issuecomment-7436993940)"))),
                DescribeRole.Theorem))));
}
