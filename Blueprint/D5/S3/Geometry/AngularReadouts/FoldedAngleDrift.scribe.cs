using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class FoldedAngleDriftDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Common rotation and unequal side rotations give an attained angular separation threshold.",
        H("Paired angular readings with bounded drift"),
        Blocks(Describe.Lean(
            DescribeId.Create("folded-angle-drift-minimum"),
            DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/FoldedAngleDrift.commonOffset_sideError_minimum"),
            H("The exact separation of the two angular pairs"),
            StatementSource.FromAuthor(Separation()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let m be the center displacement and g the difference of the two side displacements. "
                    + "A common shift d has absolute value at most twice the common offset budget ν. "
                    + "The signed errors e₁ and e₂ have absolute value at most twice the side budget r. "
                    + "Take both budgets nonnegative. The attainable discrepancies are the larger of "
                    + "the magnitudes of m+d+g/2+e₁ and m+d−g/2+e₂ for these admissible shifts.")),
                Paragraph(Text("Before applying the side shifts the larger magnitude is |m+d|+|g|/2. "
                    + "A common shift toward zero reduces |m+d| to max(0,|m|−2ν). "
                    + "Each side shift can reduce its own magnitude by up to 2r. "
                    + "Clipping each of these shifts to its permitted interval attains the stated least value."))),
            DescribeRole.Theorem))));

    private static Formula Separation()
    {
        var center = F.Id("m");
        var difference = F.Id("g");
        var common = F.Id("nu");
        var side = F.Id("r");
        return Disp(Call("max", D(0), Seq(Frac, Grp(Call("abs", difference)), Grp(D(2)), Plus,
            Call("max", D(0), Seq(Call("abs", center), Minus, D(2), common)), Minus, D(2), side)));
    }
}
