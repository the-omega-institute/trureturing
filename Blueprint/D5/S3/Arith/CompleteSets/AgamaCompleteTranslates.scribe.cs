using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CompleteSets;

internal sealed class AgamaCompleteTranslatesDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/CompleteSets/AgamaCompleteTranslates";
    private const string DigestText =
        "The complete shifts of {3, 6} are exactly {-9, -6, -5, -4, -3, 0}, and zero works below any positive bound.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        DigestText,
        H("Complete translates of finite integer sets"),
        Blocks(
            Paragraph(Text("Agama’s Question 2 reads, “If the set F is complete, does there exist some "
                + "integer s < M such that F + {s} is complete?” Both arXiv versions leave M "
                + "free and give no restriction on its sign. Here addition is pointwise, and completeness "
                + "means that the sum of the distinct elements divides their product. "
                + "[ArXiv v1, §5](https://arxiv.org/pdf/1802.05124v1#page=6) · "
                + "[ArXiv v2, Definition 3.1 and §5](https://arxiv.org/pdf/1802.05124v2#page=6)")),
            Node("complete_pair_iff", "Sum and difference criterion",
                All(Seq(Complete(Pair), Sp, Iff, Sp, A, Sp, Eq, Sp, B, Sp, Lor, Sp,
                    D(4), Sp, Paren(Sum), Sp, Mid, Sp, Square(Sum), Sp, Minus, Sp, Square(Difference))),
                "For distinct entries the product is ab. Four times this product equals "
                + "(a+b)² − (b−a)². If the entries coincide, the set is a complete singleton."),
            Node("complete_pair_iff_of_odd_sum", "Odd sum",
                All(Seq(Call("Odd", Sum), Sp, Rightarrow, Sp, Paren(Seq(Complete(Pair), Sp, Iff, Sp,
                    Sum, Sp, Mid, Sp, Square(Difference))))),
                "An odd sum is coprime to four and the entries are distinct. Removing the factor four "
                + "and subtracting the square of the sum leaves divisibility by the squared difference."),
            Node("complete_pair_iff_of_even_sum", "Even sum",
                All(Seq(A, Sp, Neq, Sp, B, Sp, Rightarrow, Sp, Call("Even", Sum), Sp, Rightarrow, Sp,
                    Paren(Seq(Complete(Pair), Sp, Iff, Sp, Sum, Sp, Mid, Sp, Square(Half(Sum)),
                        Sp, Minus, Sp, Square(Half(Difference)))))),
                "If the distinct entries have even sum, both halves are integral and their squared difference is ab."),
            Node("not_complete_pair_of_sum_zero", "Distinct zero-sum pair",
                All(Seq(A, Sp, Neq, Sp, B, Sp, Rightarrow, Sp, Sum, Sp, Eq, Sp, D(0), Sp, Rightarrow,
                    Sp, Neg, Sp, Complete(Pair))),
                "A distinct zero-sum pair has nonzero product, so its sum cannot divide its product."),
            Node("complete_translate_three_six_iff", "Exact shifts of the pair {3, 6}",
                Seq(Forall, Sp, S, Colon, Sp, Z, Comma, Sp, Complete(Translate(ThreeSix)), Sp, Iff, Sp,
                    S, Sp, InMacro, Sp, Set(MinusNumber(9), MinusNumber(6), MinusNumber(5),
                        MinusNumber(4), MinusNumber(3), D(0))),
                "The translated sum is 2s+9 and the difference stays 3. Thus 2s+9 must be a "
                + "signed divisor of 9. The six signed divisors give exactly the listed shifts."),
            Node("exists_complete_translate_three_six_iff", "Exact bound for the pair {3, 6}",
                Seq(Forall, Sp, M, Colon, Sp, Z, Comma, Sp, Paren(ExistsShift(ThreeSix)), Sp,
                    Iff, Sp, MinusNumber(9), Sp, Lt, Sp, M),
                "The least complete shift is −9, and the bound is strict."),
            Node("three_six_counterexample_at_neg_nine", "A prescribed bound can fail",
                Seq(Complete(ThreeSix), Sp, Land, Sp, Neg, Sp,
                    Paren(ExistsShift(ThreeSix, MinusNumber(9)))),
                "The pair {3, 6} is complete, with product 18 and sum 9. If M is an arbitrary "
                + "prescribed integer, M = −9 gives a counterexample."),
            Node("exists_complete_translate_of_pos_bound", "Every positive bound admits a shift",
                Seq(Forall, Sp, SetF, Colon, Sp, Call("Finset", Z), Comma, Sp, M, Colon, Sp, Z, Comma,
                    Sp, Complete(SetF), Sp, Rightarrow, Sp, D(0), Sp, Lt, Sp, M, Sp, Rightarrow,
                    Sp, Paren(ExistsShift(SetF))),
                "For M > 0 the zero shift preserves F. If M may be chosen, the single choice M = 1 "
                + "works for every complete F."),
            Paragraph(Text("For the universal reading over all complete finite integer sets, the condition "
                + "M > 0 is also necessary. Negation preserves completeness by Agama’s Theorem 3.2(vi) "
                + "applied with multiplier −1 in both directions. Thus the complete shifts of {−3, −6} "
                + "are the negatives of the listed shifts, with least shift 0. This rules out M ≤ 0. "
                + "For a bound depending on F, any element a of F supplies a complete shift s = −a "
                + "because the translated product is zero. Theorem 3.4 uses this same zero-product "
                + "argument for the normalized set. "
                + "[ArXiv v2, Theorems 3.2 and 3.4](https://arxiv.org/pdf/1802.05124v2#page=2)")),
            Paragraph(Text("The journal record gives the publication metadata. Its accessible preview "
                + "does not establish whether the journal text specifies M. "
                + "[Journal article](https://doi.org/10.1007/s13226-020-0433-5)")))));

    private static DocumentBlock Node(string name, string title, Formula statement, string explanation) =>
        Describe.Lean(DescribeId.Create("agama-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Gid + "." + name), H(title), StatementSource.FromAuthor(Disp(statement)),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    private static readonly Formula A = F.Id("a");
    private static readonly Formula B = F.Id("b");
    private static readonly Formula M = F.Id("M");
    private static readonly Formula S = F.Id("s");
    private static readonly Formula SetF = F.Id("F");
    private static readonly Formula Z = Seq(Mathbb, Grp(F.Id("Z")));
    private static readonly Formula Sum = Seq(A, Sp, Plus, Sp, B);
    private static readonly Formula Difference = Seq(B, Sp, Minus, Sp, A);
    private static readonly Formula Pair = Set(A, B);
    private static readonly Formula ThreeSix = Set(D(3), D(6));

    private static Formula All(Formula body) =>
        Seq(Forall, Sp, A, Colon, Sp, Z, Comma, Sp, B, Colon, Sp, Z, Comma, Sp, body);

    private static Formula Complete(Formula set) => Call("Complete", set);

    private static Formula Set(params Formula[] elements) => new Formula.SetLiteral([.. elements]);

    private static Formula Translate(Formula set) => Seq(set, Sp, Plus, Sp, Set(S));

    private static Formula ExistsShift(Formula set, Formula? bound = null) =>
        Seq(Exists, Sp, S, Colon, Sp, Z, Comma, Sp, S, Sp, Lt, Sp, bound ?? M,
            Sp, Land, Sp, Complete(Translate(set)));

    private static Formula Square(Formula expression) => Seq(Paren(expression), Caret, Grp(D(2)));

    private static Formula Half(Formula expression) => Seq(Frac, Grp(expression), Grp(D(2)));

    private static Formula Paren(Formula expression) => Seq(Open, expression, Close);

    private static Formula MinusNumber(byte value) => Seq(Minus, D(value));
}
