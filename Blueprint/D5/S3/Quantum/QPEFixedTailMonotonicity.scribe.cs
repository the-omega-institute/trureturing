using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum;

internal sealed class QPEFixedTailMonotonicityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fixed-count circular QPE tails", H("Fixed-count circular QPE tails"), Blocks(
            Describe.Lean(DescribeId.Create("fixed-tail-strict-increase"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/QPEFixedTailMonotonicity.evenGridFixedTail_strictMonoOn_and_continuousOn"),
                H("Strict increase and continuity from center to midpoint"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let Q = 2^(n + 1) and remove the closest N labels in the folded ordering, with 1 ≤ N < Q. The sum of the remaining Fourier probabilities is continuous and strictly increasing for folded offset a in [0, 1/2], including both endpoints.")),
                    Paragraph(Text("For odd N the retained distances pair as j − a and j + a, with the antipodal singleton M − a last. Convexity of the inverse sine square makes each denominator pair nondecreasing with a. The singleton denominator weight is also nondecreasing. The common sine square increases strictly.")),
                    Paragraph(Text("For even N the retained distances pair as j + a and j + 1 − a. With b = π/Q and t = b(1/2 − a), let G(t) be the sum of inverse sine squares at the paired angles. Both angles lie in [b, π/2]. The curvature bound G″ ≤ (2 + 6/b²)G, together with G′(0) = 0 and monotonicity of G, gives G′(t) ≤ (2 + 6/b²)tG(t). Since 2 + 6/b² < 2Q² and tan(Qt) ≥ Qt, the pair weight cos²(Qt)G(t) decreases strictly as t increases. Continuity also follows directly from the finite Fourier amplitude sum."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Quantum/QPECircularTailThreshold"))]));
}
