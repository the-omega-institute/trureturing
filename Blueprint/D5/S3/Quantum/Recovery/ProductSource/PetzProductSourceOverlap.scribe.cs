using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProductSource;

internal sealed class PetzProductSourceOverlapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Physical product-source Petz overlap",
        H("Product-source ordinary Petz trace bound"),
        Blocks(Describe.Lean(
            DescribeId.Create("ordinary-petz-product-source-trace-bound"),
            DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProductSource/PetzProductSourceOverlap.ordinaryPetz_trace_bound"),
            H("The common purification factor controls the physical trace error"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let P and the joint reference sigma be positive semidefinite, with Tr P = 1 and retained marginal Q = Tr_E sigma. Assume Q and kappa are positive definite and Tr kappa = 1, and let tau = P tensor kappa. The Petz output rho_P is the canonical partialTracePetz action on P for reference sigma.")),
                Paragraph(Text("For z = Tr(tau sqrt(sigma) (Q tensor kappa)^(-1/2)), the bounds are ||tau - rho_P||_1^2 <= 4(1 - |z|^2) and |z| <= F_root(tau, rho_P). The comparison uses the trace norm and permits singular P and sigma.")),
                Paragraph(Text("This is the common physical purification step in Theory #111, Section 37, and Theory #112, Section 38. The former identifies z as a positive spectral average on the distinct-environment block family. The latter identifies its real part through the grouped Kirkwood-Dirac law."))),
            DescribeRole.Theorem))));
}
