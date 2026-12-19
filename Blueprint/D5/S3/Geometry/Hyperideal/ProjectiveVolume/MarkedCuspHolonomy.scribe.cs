using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class MarkedCuspHolonomyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ambient developing holonomy of a marked doubled octahedral cusp",
        H("Ambient developing holonomy of a marked doubled octahedral cusp"), Blocks(
            Describe.Lean(DescribeId.Create("old-polar-marked-returns"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedCuspHolonomy.old_polar_marked_returns"),
                H("Literal old and polar face words develop as commuting parabolics"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The normalized light-cone side reflection fixes the literal face and preserves the Lorentz quadratic form. The product over an opposite pair is an explicit parabolic, and iteration gives the old strip return and the polar double return. On a unit horosphere the marks translate by the strip degree and by two square sides. Their action is faithful already at any point off the cusp null plane, so local seam compatibility is not global single-valued development. The incidence replay instantiates the fixed ideal carrier separately; this does not solve the positive-angle realization or general CFMP."))), DescribeRole.Theorem))));
}
