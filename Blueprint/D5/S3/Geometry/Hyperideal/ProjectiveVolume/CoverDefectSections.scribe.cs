using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class CoverDefectSectionsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite-section source counts for cover discrepancy",
        H("Finite-section source counts for cover discrepancy"), Blocks(
            Describe.Lean(DescribeId.Create("finite-section-source-count"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CoverDefectSections.finite_section_source_count"),
                H("Coercive finite sections bound interior discrepancy by sparse source count and depth tail"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On an arbitrary owner type with finite individual stars, compare a bounded row solution to its coercive finite section. The shared row equation gives homogeneous depth propagation, while the finite quadratic form and the source support bound its squared energy. The combined quantitative estimate does not require global summability or finite ambient owner space. The actual hyperideal Hessian certificate and existence of the finite section remain written geometric and linear-algebraic inputs."))),
                DescribeRole.Theorem))));
}
