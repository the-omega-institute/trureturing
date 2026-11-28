using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.GRH.New.Endgame;

internal sealed class LinearWindowDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Polar errors and linear windows", H("Polar errors and linear windows"),
        Blocks(
            Describe.Lean(DescribeId.Create("signed-moment-linear-window"),
                DeclarationHandle.Create("D5/S3/Zeros/GRH/New/Endgame/LinearWindow.exists_linear_window_sub_mul_le"),
                H("A uniform good scale in a linear window"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let E and F be real functions, with residue functions r and q respectively, satisfying IsPolar E r and IsPolar F q. For each error this means measurability, an exponential envelope on nonnegative inputs, and a meromorphic continuation Phi of its Laplace transform from Re(s) > 2. The function (s-1) Phi(s) is analytic near every point with Re(s) >= 1, and the limits of (z-rho) Phi(z) at every rho with Re(rho) > 0 equal the prescribed residues.")),
                    Paragraph(Text("Then there is a real constant C > 1 such that, for every sufficiently large real t and every real X with 0 <= X <= exp(t), some real u satisfies t <= u <= Ct and E(u) - X F(u) <= exp(-t). The threshold for t is uniform in X. The constant C depends on a common moment radius of the two errors.")),
                    Paragraph(Text("Choose delta = log(R)-log(3), C = 99/delta and k = ceil(Ct/9). If the conclusion fails on [t,Ct], add two positive exponential tails to exp(-3v)(E(v)-XF(v)-exp(-t)). Their sum is nonnegative on v > 0. Integration against v^k gives two positive tail contributions and an upper bound on the signed-moment contribution, each smaller than one third of k! exp(-t)/3^(k+1), contradicting the negative constant contribution.")),
                    Paragraph(Text("The signed-moment selection theorem is Omega.Analysis.exists_linear_window_of_signed_moments. Its proof requires only exponential envelopes and bounds on the absolute values of signed factorial Laplace integrals, without bounds on the integrals of the absolute values. IsPolar.eventually_moment_le supplies these inputs for both errors: intersect its two eventual radius conditions with (3,4) and choose one common radius. The resulting linear window sharpens the quadratic window [t,t^2]. Further arithmetic input is needed to establish a prime-error bound or a complete proof of the Riemann hypothesis."))),
                DescribeRole.Theorem))));
}
