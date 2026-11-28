using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.GibbsOverlap;

internal sealed class PetzIntegerQutritOverlapDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Recovery/GibbsOverlap/PetzIntegerQutritOverlap.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An integer qutrit witness refutes the universal half-time polar overlap lower bound.",
        H("Integer Qutrit Polar-Overlap Witness"),
        Blocks(
            Paragraph(Text(
                "The kernel-checked source uses the integer Hermitian matrices "
                + "A = [[2,6,-1],[6,4,1],[-1,1,1]] and "
                + "B = [[-9,-6,1],[-6,-3,-1],[1,-1,8]]. "
                + "The Taylor recurrence stores X^n and n! times the truncated exponential sum. "
                + "For Y = B - 9I, the exact integer floor certificate at degree 100 gives the displayed "
                + "entry bounds for K = exp(A) exp(Y). The row-sum norm bounds are ||A|| <= 11 and ||Y|| <= 25, "
                + "and the degree-101 tails are at most 10^-18. "
                + "After the scalar shift, exp(-18) exp(A+B) exp(A) exp(B) is bounded in trace norm by "
                + "801763/1638400 < 1/2, while exp(-18) Tr exp(2(A+B)) = 1 + exp(-16) + exp(-32) > 1. "
                + "Hence ||exp(A+B) exp(A) exp(B)||_1 < Tr exp(2(A+B)). "
                + "The Lean declaration integer_certificate supplies the floor table, "
                + "and rational_certificate supplies the rational bounds.")),
            Describe.Lean(
                DescribeId.Create("overlap-word"),
                DeclarationHandle.Create(Module + "overlap"),
                H("The exponential overlap word"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("overlap"), Sp, Eq, Sp,
                    Call("exp", Add(F.Id("A"), F.Id("B"))), Sp,
                    Call("exp", F.Id("A")), Sp, Call("exp", F.Id("B"))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The factors are multiplied in the displayed order."))),
                DescribeRole.Definition),
            Lemma("row-sum-operator-norm", "row_sum_le", "A row-sum bound on the operator norm",
                "For a complex qutrit matrix X and a real r ≥ 0, if each row's sum of "
                + "absolute entries is at most r, then the infinity-induced operator norm of X is at most r."),
            Lemma("a-operator-norm", "norm_A_le", "The row-sum norm of A is at most eleven",
                "The infinity-induced operator norm of A is at most 11."),
            Lemma("scaled-overlap-bound", "normalized_overlap_bound", "The scaled overlap norm bound",
                "The trace norm of exp(−18) times the overlap word is at most 801763/1638400."),
            Lemma("comparison-partition-trace", "comparison_trace", "The exact comparison trace",
                "The real trace of exp(2(A+B)) equals exp(−14) + exp(2) + exp(18)."),
            Describe.Lean(
                DescribeId.Create("strict-integer-witness"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/GibbsOverlap/PetzIntegerQutritOverlap.polar_optimized_overlap_lt"),
                H("Strict integer qutrit witness"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A = Aᴴ and B = Bᴴ, and the certified exponential estimates prove the strict reverse "
                    + "of the proposed polar-optimized half-time inequality."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The closed claim quantifies over every pair H and J of Hermitian 3 by 3 complex matrices and "
                + "asserts Tr exp(H+J) <= ||exp((H+J)/2) exp(H/2) exp(J/2)||_1. "
                + "The source instantiates it at H = 2A and J = 2B. "
                + "The scalar half-time factors reduce definitionally to exp(A+B), exp(A), and exp(B), "
                + "so the strict witness is a literal kernel proof of Not of that universal claim.")),
            Describe.Lean(
                DescribeId.Create("universal-claim-refuted"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/GibbsOverlap/PetzIntegerQutritOverlap.result"),
                H("The universal half-time polar claim is false"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The closed claim is universally quantified. Its negation follows from the two concrete "
                    + "Hermitian witness matrices and the strict inequality."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The faithful physical realization uses two classical flag blocks. For arbitrary Hermitian H and J, "
                + "put M = exp(H), N = Tr exp(J), Q = exp(J)/N, P = I/3, D1 = epsilon M, and "
                + "D2 = I - epsilon M for 0 < epsilon < 1/||M||. The joint reference has blocks D_i/3. "
                + "The joint alternative has X1 = X2 = Q/2, and the channel is the partial trace over the flag. "
                + "With Omega_i = exp(log D_i + log Q), K_i = sqrt(Omega_i) sqrt(D_i) sqrt(Q), "
                + "Z = sum_i Tr Omega_i, root fidelity is (sum_i ||K_i||_1)/sqrt(Z), and the real overlap "
                + "uses sum_i Re Tr K_i. The first flag is exactly "
                + "Omega1 = (epsilon/N) exp(H+J) and "
                + "K1 = (epsilon/N) exp((H+J)/2) exp(H/2) exp(J/2).")),
            Paragraph(Text(
                "For the explicit weight epsilon = 2^(-100), let f_i = ||K_i||_1 - Tr Omega_i. "
                + "The matrix certificate gives f_1 < -epsilon exp(18)/(2N). Schatten Hölder gives "
                + "f_2 <= (Tr D2 Q - Tr Omega2)/2. Scalar spectral Jensen in an eigenbasis of Q "
                + "gives Tr Omega2 >= 1 + Tr Q log D2. The scalar inequality log(1-x) >= -x-x² "
                + "on [0,1/2] then gives f_2 <= epsilon² ||M||²/2. The row-sum bounds "
                + "||A|| <= 11 and ||B|| <= 16 imply ||M|| <= exp(22) and N <= 3 exp(32). "
                + "Using exp(1) < 3 and 3^5 < 2^8 gives epsilon exp(22) < 1/2 and "
                + "epsilon exp(44) < exp(-14)/3. Thus f_1 + f_2 < 0 and the actual two-flag "
                + "root fidelity is smaller than sqrt(Z). This source comparison uses the "
                + "physical partial trace and the joint states with marginals P = I/3 and Q.")),
            Paragraph(
                Text("The faithful partial-trace counterexample is formalized in "),
                Ref("D5/S3/Quantum/Recovery/GibbsOverlap/PetzQutritPhysicalRefutation.exists_faithful_qutrit_two_flag_petz_fidelity_failure"),
                Text(". For the same reference and Q, "
                + "take alternative blocks epsilon Q and (1-epsilon)Q. The entropy loss is "
                + "epsilon Tr Q (exp(H)-I-H) + O(epsilon²) with strictly positive leading coefficient. "
                + "The actual recovery residual is O(epsilon) in trace norm, so the squared residual "
                + "divided by the loss tends to zero on that path.")))));

    private static DocumentBlock Lemma(string id, string name, string title, string prose) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
        StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), DescribeRole.Lemma);
}
