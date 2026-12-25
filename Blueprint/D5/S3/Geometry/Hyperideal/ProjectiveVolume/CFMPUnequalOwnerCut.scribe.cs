using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class CFMPUnequalOwnerCutDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Unequal owner budgets need genuinely weighted cuts",
        H("Unequal owner budgets need genuinely weighted cuts"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-unequal-actual-weighted"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPUnequalOwnerCut.actual_weighted_owner_cut"),
                H("The literal weighted owner cut with its exact floor correction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Select 136 actual physical corner inequalities in the corrected doubled carrier. Their multiset contains every occurrence of owner zero twice, each occurrence of owners two and six once, and 260 surplus occurrences. After subtraction of the floor contribution, the weighted cap is 136 normalized corner units. No geometric shared-length claim is inferred."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-unequal-proj-iff"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPUnequalOwnerCut.three_owner_projection_iff"),
                H("The three-owner projection has two nontrivial weighted facets"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The type counts are two active triangles, four cells with just the first two owners, four with just the last two, 120 with only the middle owner, and 30 empty. The middle budget capacity depends on the minimum of the two triangle allocations. The eight inequalities characterize the aggregate model."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-unequal-group-allocation"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPUnequalOwnerCut.projection_group_allocation"),
                H("Construct the four group loads directly from a feasible facet test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Allocate the two outer loads by their minimum required triangle contributions and the middle-budget excess. Split the middle demand in proportion to the four remaining capacities, also covering the zero-capacity case. Group loads are assigned uniformly over identical cells; this final conversion is written, not a native assignment theorem."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-unequal-positive-fixture"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPUnequalOwnerCut.weighted_positive_fixture"),
                H("A positive target passes the unweighted cuts and fails the weighted cut"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The base targets six, 124 and one have weighted value 137 against cap 136. Scale them by 999/1000 and add 1/10000 for each owner. Each nonempty subset has capacity at least six, so these tests still pass; the true weighted bound still fails even after setting a positive occurrence floor and scaling back to the original budget units."))), DescribeRole.Theorem))));
}
