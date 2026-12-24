using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.DiophantineApproximation;

internal sealed class FixedProbeCollisionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/DiophantineApproximation/FixedProbeCollision.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Remainders of k fixed numbers at most N cannot tell all moduli up to N apart once N reaches 27^(2^(k+1)).",
        H("Fixed remainder probes need a growing budget"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fixed-probe-collision"),
                DeclarationHandle.Create(Prefix + "fixed_probe_collision"),
                H("A modulus and its double with equal readings"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here k and N are natural numbers, with k = 0 allowed, and the probes a_1, ..., a_k are natural numbers at most N. "
                        + "The reading vector r(d) consists of the remainders a_i mod d for i from 1 to k. The first line is the hypothesis on the probes. The second line gives a modulus d "
                        + "such that d and 2d, both in the range from 1 to N, have the same reading vector. The third and fourth lines state the "
                        + "consequence for probes that separate the moduli, which means that r is injective on the integers from 1 to N. "
                        + "There [1, N] stands for the integers from 1 to N.")),
                    Paragraph(Text(
                        "The remainders of a modulo d and modulo 2d agree exactly when the integer part of a/d is even. So it suffices to find d for which "
                        + "every a_i/d lies in an interval from 2n to 2n + 1 with n an integer. Put t_i = a_i/N, a number from 0 to 1.")),
                    Paragraph(Text(
                        "First choose a set L of large coordinates. For a set L on which every t_i is positive let R be the product of 9/t_i over i in L. "
                        + "Take L of the largest size among the sets with R at most 27^(2^|L| - 1). The empty set qualifies with R = 1. If a coordinate i outside L had "
                        + "t_i > 1/(3R), adding it would multiply R by 9/t_i < 27R, and the new product would be below 27R^2, "
                        + "so the larger set would qualify too. Hence t_i is at most 1/(3R) for every i outside L.")),
                    Paragraph(Text(
                        "Next use a box argument with box sizes that depend on the probes. For i in L let M_i be 8/t_i rounded up, which is at most 9/t_i. "
                        + "Two of the points q(t_i), with q from 0 to the product of the M_i and coordinates read modulo 1, share a box with sides 1/M_i. Their difference "
                        + "gives an integer q from 1 to R for which each q t_i is within t_i/8 of an integer. Put z = q + 1/4. "
                        + "For i in L the number t_i z lies above an integer by at least t_i/8 and at most 3t_i/8. For i outside L it lies between 0 and "
                        + "(R + 1/4)/(3R), which is at most 5/12. So every t_i z exceeds some integer n_i by at least 0 and at most 5/12.")),
                    Paragraph(Text(
                        "Finally let d be the integer part of N/(2z). Since z is at most 27^(2^k - 1) + 1/4 and N is at least 27^(2^(k+1)), "
                        + "d exceeds 12z. Rounding down changes a_i/d by so little that it stays from 2n_i up to, but not including, 2n_i + 1. "
                        + "This proves the second line. If the probes separate the moduli, d and 2d cannot have equal readings, so N is below the threshold. "
                        + "Two logarithms turn this into the fourth line.")),
                    Paragraph(Text(
                        "The bound on the probes is needed. The single probe lcm(1, ..., N) - 1 has remainder d - 1 modulo every d from 1 to N and separates "
                        + "all of them. The condition N at least 2 in the fourth line keeps the inner logarithm positive. "
                        + "For N at most 1 the Lean inequality also holds, but only because Lean sets the logarithm of 0 to 0, so it says nothing there. "
                        + "The threshold is not claimed to be optimal. "
                        + "Equal box sizes in all coordinates, as in the usual simultaneous Dirichlet theorem, do not give the bound used here, "
                        + "because the smallest large coordinate would then fix the size of every box.")),
                    Paragraph(Text(
                        "Because the binary logarithm of ln 27 is less than 2, the fourth line implies that k exceeds the binary logarithm of ln N minus 3. "
                        + "This weaker natural-logarithm form is a remark and is not part of the Lean statement.")),
                    Paragraph(Text(
                        "No source for this statement was found in the literature searched, and no novelty is claimed. A different problem is the discriminator of "
                        + "L. K. Arnold, S. J. Benkoski and B. J. McCabe, The discriminator (a simple application of Bertrand's postulate), "
                        + "American Mathematical Monthly 92 (1985), 275-277. It asks for the least modulus that separates given numbers, whereas here the "
                        + "numbers are fixed and have to separate the moduli. That paper was not opened. The description rests on the abstract of a later paper, "
                        + "arXiv:1605.00092."))),
                DescribeRole.Theorem))));

    private static readonly Formula K = F.Id("k"), N = F.Id("N"), Dd = F.Id("d"), E = F.Id("e"), I = F.Id("i");

    private static Formula Threshold() => Seq(D(2, 7), Caret, Grp(Seq(D(2), Caret, Grp(Seq(K, Plus, D(1))))));

    private static Formula Probe() => Seq(F.Id("a"), Underscore, Grp(I));

    private static Formula LogBase(Formula b, Formula arg) => Seq(Log, Underscore, Grp(b), Open, arg, Close);

    private static Formula Residue(Formula modulus) => Seq(Probe(), Sp, Mathrm, Grp(F.Id("mod")), Sp, modulus);

    private static Formula Reading(Formula modulus) => Seq(F.Id("r"), Open, modulus, Close);

    private static Formula Separates() => Seq(
        Open, Forall, Sp, Dd, Comma, Sp, E, Sp, InMacro, Sp, OpenBracket, D(1), Comma, Sp, N, CloseBracket, Comma, Sp,
        Reading(Dd), Eq, Reading(E), Sp, Rightarrow, Sp, Dd, Eq, E, Close);

    private static Formula Statement() => Disp(new Formula.Aligned([
        Seq(Amp, Open, Forall, Sp, I, Comma, Sp, Probe(), Sp, Le, Sp, N, Close, Sp, Rightarrow),
        Seq(Amp, OpenBracket, Open, Threshold(), Sp, Le, Sp, N, Sp, Rightarrow, Sp, Exists, Sp, Dd, Comma, Sp,
            D(1), Sp, Le, Sp, Dd, Sp, Land, Sp, D(2), Dd, Sp, Le, Sp, N, Sp, Land, Sp,
            Forall, Sp, I, Comma, Sp, Residue(Dd), Eq, Residue(Seq(Open, D(2), Dd, Close)), Close, Sp, Land),
        Seq(Amp, Open, Separates(), Sp, Rightarrow, Sp, N, Sp, Lt, Sp, Threshold(), Close, Sp, Land),
        Seq(Amp, Open, Separates(), Sp, Land, Sp, D(2), Sp, Le, Sp, N, Sp, Rightarrow, Sp,
            LogBase(D(2), LogBase(D(2, 7), N)), Sp, Minus, Sp, D(1), Sp, Lt, Sp, K, Close, CloseBracket),
    ]));
}
