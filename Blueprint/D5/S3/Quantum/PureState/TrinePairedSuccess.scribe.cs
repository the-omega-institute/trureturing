using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.PureState;

internal sealed class TrinePairedSuccessDocument : IScribeDocumentDefinition
{
    private static Formula Ratio(int numerator, int denominator) =>
        new Formula.Fraction(new Formula.Number(numerator), new Formula.Number(denominator));

    private static Formula Par(params Formula[] terms) => Seq(Open, Seq(terms), Close);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);

    private static Formula Outer(string name) => Seq(F.Id(name), F.Id(name), Caret, Grp(Star));

    public DocumentDefinition Create()
    {
        Formula success = F.Id("S");
        Formula failure = F.Id("R");
        Formula t = F.Id("t");
        Formula pairSum = Call("P", success);
        Formula third = Call("T", success);
        Formula feasible = Call("F", success, failure);
        Formula cap = Ratio(12, 7);
        Formula ceiling = Ratio(9, 16);
        Formula interval = Seq(D(0), Sp, Le, Sp, t, Sp, Le, Sp, ceiling);
        Formula atOptimum = Par(feasible, Sp, Land, Sp, pairSum, Eq, cap, Sp, Land, Sp, third, Eq, t);
        Formula successForm = Seq(success, Eq, Ratio(6, 7), Outer("v"), Plus, t, Outer("e"));
        Formula failureForm = Seq(failure, Eq, Ratio(1, 7), Outer("w"), Plus,
            Par(ceiling, Minus, t), Outer("e"));

        return DocumentDefinition.Create(ScribeNode.Create(
            "The sharp success sum for a designated pair of trine inputs and the compatible third-label probabilities.",
            H("Paired-label success in heralded trine cloning"),
            Blocks(
                Paragraph(Text("Let ω be any primitive cube root of unity and let σ be any permutation "
                    + "of the three labels. The favored labels are σ(0) and σ(1), and the third label is σ(2). "
                    + "Write A and B for the two-copy and three-copy Gram matrices. For arbitrary complex "
                    + "three-by-three matrices S and R, let F(S,R) mean S and R are positive semidefinite "
                    + "and R = A − B ∘ S. Let P(S) be the sum of the real parts of the two favored diagonal "
                    + "entries and T(S) the real part of the third diagonal entry.")),
                Paragraph(Text("Let v, w and e be the column vectors obtained from (1,−1,0), (1,1,7/4) "
                    + "and (0,0,1), respectively. To obtain any of the three vectors in the original "
                    + "coordinates, take the coordinate at σ inverse of i and multiply it by the conjugate of ω to the power i.")),
                Paragraph(Text("The primitive root keeps the input rays distinct. At ω = 1, identical inputs admit "
                    + "the all-ones success Gram and zero residual, giving a pair sum of two. Distinct labels matter too. "
                    + "In the phase coordinates the success Gram with diagonal (9/10, 0, 0) and no cross entries is feasible. "
                    + "Counting its first label twice would give 9/5. Both positivity conditions matter. Under the exact "
                    + "residual relation, the success Gram 3I − 2J gives zero residual and pair sum two when success "
                    + "positivity is dropped, where J is the all-ones matrix. The success Gram I gives an indefinite "
                    + "residual and pair sum two when residual positivity is dropped. Without the residual relation, "
                    + "S = I and R = 0 also give two. These examples are checked by direct substitution.")),
                Describe.Lean(DescribeId.Create("paired-success-optimum"),
                    DeclarationHandle.Create("D5/S3/Quantum/PureState/TrinePairedSuccess.paired_success_optimum"),
                    H("Sharp pair sum and complete third-label interval"),
                    StatementSource.FromAuthor(Disp(new Formula.Aligned([
                        Seq(Amp, Forall, Sp, success, Comma, failure, Comma, Sp,
                            feasible, Sp, Rightarrow, Sp, pairSum, Sp, Le, Sp, cap, Comma),
                        Seq(Amp, Forall, Sp, t, InMacro, Seq(Mathbb, Grp(F.Id("R"))), Comma, Sp,
                            Forall, Sp, success, Comma, failure, Comma, Sp, atOptimum, Sp, Leftrightarrow, Sp),
                        Seq(Amp, Sp, Par(interval, Sp, Land, Sp, successForm, Sp, Land, Sp, failureForm), Comma),
                        Seq(Amp, Forall, Sp, t, InMacro, Seq(Mathbb, Grp(F.Id("R"))), Comma, Sp,
                            Par(Exists, Sp, success, Comma, failure, Comma, Sp, atOptimum),
                            Sp, Leftrightarrow, Sp, interval)
                    ]))),
                    AssessedProvenance.FromRepo(),
                    Blocks(
                        Paragraph(Text("For the upper bound, the pair-sum gap is a nonnegative sum of one quadratic "
                            + "form in the success Gram and one in the failure Gram. At equality both tested vectors "
                            + "belong to the corresponding kernels. The two equations in the third row fix the two cross entries of the success Gram.")),
                        Paragraph(Text("The remaining success diagonal and the complementary failure quadratic form give exactly the two "
                            + "endpoints. Positive combinations of the indicated outer products exhibit every intermediate value."))),
                    DescribeRole.Theorem))));
    }
}
