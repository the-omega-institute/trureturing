using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress;

internal sealed class AreaReaderDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform planar area on the root triangle and exact prefix depth.",
        H("Sharp prefix depth under uniform planar area"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("planar-phase-tie-law"),
                DeclarationHandle.Create(Module + "any_tie_convention_probability"),
                H("Area probability for arbitrary boundary assignments"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The cells cover the root triangle and different cells intersect only in measure-zero sets. Any assignment of shared boundary points yields the same normalized Lebesgue area for each decoded label."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("planar-phase-sharp-depth"),
                DeclarationHandle.Create(Module + "planar_reader_optimal_depth"),
                H("The exact least worst-case depth"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the ten target phases, the least fixed bound on the required number of digits is four. Shorter stopped outputs can be treated as constant on their extensions to the bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("planar-phase-odd-refinement"),
                DeclarationHandle.Create(Module + "planar_reader_central_refinement"),
                H("The central prefix must be refined"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In every depth-four realization, each of the two phases of mass twenty-five over two hundred fifty-six receives an odd number of the four children of the central prefix three-three-three."))),
                DescribeRole.Theorem))));
}
