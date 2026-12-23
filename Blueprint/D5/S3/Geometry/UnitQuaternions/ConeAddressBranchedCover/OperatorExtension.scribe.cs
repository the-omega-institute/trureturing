using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class OperatorExtensionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The transported rational address algebra detects each nonidentity cone meridian",
        H("The transported rational address algebra detects each nonidentity cone meridian"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("klein-original-cone-commutant"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OperatorExtension.original_meridians_commutant"),
                H("The four actual meridian constraints"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The four meridians give exactly the three nonzero translations of the Klein group, with one repeated. With the identity included, their commutant agrees with the frozen rational character algebra."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein-cone-one-sheet"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OperatorExtension.one_sheet_meridian_obstructs"),
                H("The degree-one obstruction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A meridian moves a basis address on either tetrahedral copy. The projector onto that address changes under this permutation and therefore prevents full extension at the point."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein-cone-square"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OperatorExtension.double_sheet_meridian_fixes"),
                H("The square fixes the full algebra"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each tetrahedral half-turn has order two. After two turns its simultaneous action on both tetrahedral copies is the identity and every rational operator is fixed."))),
                DescribeRole.Theorem))));
}
