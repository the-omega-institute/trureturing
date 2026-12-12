using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class AffineTraceRootDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The strictly dominant affine trace equation has a unique root with quantitative stability.",
        H("Affine trace root under a Lipschitz margin"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("affine-trace-root"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/AffineTraceRoot.affine_trace_root"),
                H("Root, slope and perturbation bounds"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let the material energy be L-Lipschitz on the real line. The affine trace row sends T to bT+k+E(d+cT). When b is strictly greater than the product of the absolute coupling and L, every signed secant between ordered points is bounded by the separation times b minus or plus that product. The lower bound gives strict monotonicity.")),
                    Paragraph(Text("Banach contraction gives a real root. The lower secant bound controls the distance from any trial point to the root by its absolute residual divided by the positive margin. The root is unique. For another affine row and any of its roots, the difference of roots is controlled by the changes of the four coefficients and the energy law evaluated at the second row's momentum. This gives explicit local Lipschitz dependence on the coefficients on a bounded-root range with a uniform positive margin.")),
                    Paragraph(Text("Where the energy has derivative v, the row derivative is b+cv, lying between the two secant margins. In the smooth material areal gauge the signed physical velocity is the energy derivative and L=1. The resulting positive derivative supplies the pointwise multiplication lapse. The weak-coordinate construction and higher-regularity canonical arguments are furnished by the experiment. [Material areal gauge](https://github.com/the-omega-institute/trureturing-experiments/pull/2847)"))),
                DescribeRole.Theorem)
        ), []));
}
