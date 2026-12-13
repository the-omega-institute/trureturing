using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.PureState;

internal sealed class TrineEqualPairFrontierDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/PureState/TrineEqualPairFrontier.";

    private static Formula Ratio(int n, int d) =>
        new Formula.Fraction(new Formula.Number(n), new Formula.Number(d));

    private static Formula Call(string name, params Formula[] terms) =>
        new Formula.Apply(F.Id(name), [.. terms]);

    public DocumentDefinition Create()
    {
        Formula p = F.Id("p");
        Formula q = F.Id("q");
        Formula maximum = F.Id("Q");
        Formula feasible = Call("F", p, q);
        Formula interval = Seq(D(0), Le, Sp, p, Le, Ratio(14, 15));
        Formula score = Call("G", p, q);
        Formula greatest = Call("Greatest", Call("F", p), maximum);

        return DocumentDefinition.Create(ScribeNode.Create(
            "The exact success region and its attained upper boundary when two trine labels have equal probabilities.",
            H("The equal-pair success frontier for heralded trine cloning"),
            Blocks(
                Paragraph(Text("Let ω be any primitive cube root of unity. Let σ be any permutation "
                    + "of the three labels. Write A and B for the two-copy and three-copy input and output Grams. "
                    + "For real p and q, F(p,q) means that there exists a positive semidefinite complex "
                    + "three-by-three success Gram S with diagonal p, q, q in σ order and positive semidefinite "
                    + "failure Gram R = A − B ∘ S. The symbol ∘ denotes entrywise multiplication. "
                    + "Fixing p, F(p) is the set of q for which F(p,q) holds.")),
                Paragraph(Text("Put b = min(q, 6 − 8q) and "
                    + "G(p,q) = √(p(q + b)/2) + 2√((1 − p)(10 − 8q + b)).")),
                Describe.Lean(DescribeId.Create("equal-pair-success-feasible-iff"),
                    DeclarationHandle.Create(Module + "equal_pair_success_feasible_iff"),
                    H("Exact feasibility for two equal success probabilities"),
                    StatementSource.FromAuthor(Disp(Seq(
                        feasible, Sp, Leftrightarrow, Sp, D(0), Le, Sp, p, Le, D(1), Sp, Land, Sp,
                        D(0), Le, Sp, q, Le, Ratio(6, 7), Sp, Land, Sp, D(2), Le, Sp, score))),
                    AssessedProvenance.FromRepo(),
                    Blocks(
                        Paragraph(Text("Conjugate both Grams by the diagonal phase matrix with entries ω to "
                            + "the label power and reorder the labels by σ. For the resulting success matrix X "
                            + "and eight times the failure matrix M, the relation is M = 6I + 2J + X − 9 diag(X), "
                            + "where J is the all-ones matrix. Test both matrices on the difference of the two "
                            + "equal-probability coordinates. This bounds the real part of their cross entry "
                            + "in X by b.")),
                        Paragraph(Text("Compress the two quadratic forms to the distinct coordinate and the "
                            + "sum of the two equal coordinates. Their nonnegative determinants bound the real "
                            + "part x of the remaining averaged cross entry and the shifted value x + 2. "
                            + "Taking the cross entry at b makes both bounds largest. Their sum must reach two. "
                            + "Conversely, take the equal-label cross entry b and both other cross entries equal "
                            + "to minus √(p(q + b)/2). The two even blocks have nonnegative diagonals and "
                            + "determinants, and the odd entries are nonnegative. Undoing the phase and the "
                            + "permutation gives the required complex Grams."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("equal-pair-success-maximum-iff"),
                    DeclarationHandle.Create(Module + "equal_pair_success_maximum_iff"),
                    H("Attained greatest common success probability"),
                    StatementSource.FromAuthor(Disp(new Formula.Aligned([
                        Seq(Amp, Call("Nonempty", Call("F", p)), Sp, Leftrightarrow, Sp, interval),
                        Seq(Amp, interval, Sp, Rightarrow, Sp, Exists, Sp, maximum, Comma, Sp,
                            greatest, Sp, Land, Sp, Call("Branch", p, maximum))
                    ]))),
                    AssessedProvenance.FromRepo(),
                    Blocks(
                        Paragraph(Text("Greatest(F(p),Q) means Q belongs to F(p) and all its elements are at "
                            + "most Q. The assertion Branch(p,Q) gives the following three formulas. "
                            + "For p ≤ 9/16 it means Q = 6/7. For 9/16 < p ≤ 338/363 it means "
                            + "that Q is the unique root in [2/3, 6/7] of "
                            + "√(p(6 − 7Q)/2) + 8√((1 − p)(1 − Q)) = 2. "
                            + "For 338/363 < p ≤ 14/15 it gives the formula below.")),
                        new DocumentBlock.DisplayFormula(Seq(maximum, Eq,
                            new Formula.Fraction(
                                new Formula.Power(new Formula.Fraction(
                                    Seq(D(2), p, Plus, Sqrt, Grp(D(7, 2), p, GroupOneMinus(p),
                                        Seq(Open, D(1, 4), Minus, D(1, 5), p, Close))),
                                    Seq(D(2, 8), Minus, D(2, 7), p)), D(2)),
                                p))),
                        Paragraph(Text("For 0 ≤ p ≤ 14/15, the score decreases strictly on 2/3 ≤ q ≤ 6/7. Evaluating "
                            + "it at 6/7 and 2/3 gives the breakpoints 9/16 and 338/363. In the last range only "
                            + "q below 2/3 is feasible. There the score inequality becomes a quadratic "
                            + "inequality in √(pq), and the larger root gives the greatest q. The designated "
                            + "label bound excludes p above 14/15."))),
                    DescribeRole.Theorem))));
    }

    private static Formula GroupOneMinus(Formula term) => Seq(Open, D(1), Minus, term, Close);
}
