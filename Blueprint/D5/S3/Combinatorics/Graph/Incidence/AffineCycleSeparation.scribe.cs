using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Incidence;
internal sealed class AffineCycleSeparationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two normalized affine cycle laws on common indexed edges are separated by exact vertex-parity witnesses.",
        H("Even affine cycle separation"), Blocks(
            Describe.Lean(DescribeId.Create("even-affine-cycle-separation"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Incidence/AffineCycleSeparation.even_affine_cycle_separation"),
                H("Exact normalized affine-moment separation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For each of two finite endpoint lists on the same indexed edges, use the uniform distribution on a translate of its binary incidence kernel. An even edge mask gives differing normalized sign moments precisely when it arises from a vertex potential with even degree-boundary pairing, and either it pairs oddly with a cycle of the other incidence system (in either direction), or its potential pairs oddly with the boundary of the difference of the two translates. Over the binary field difference equals sum. The signed-shift branch uses only the first potential: if no potential exists on the second side, the first branch already separates."))), DescribeRole.Theorem),
            Paragraph(Text("Additive-character orthogonality and the dual-map annihilator identity are reused from Mathlib. Parallel edges are separate indices; loops contribute both incidences, which cancel in the binary field. No simplicity, connectivity, prescribed parity solver, or optimized query cost is assumed or claimed.")))));
}
