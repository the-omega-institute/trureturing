using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class QuaternaryGrayCornersDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/QuaternaryGrayCorners";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Gray coordinates separate a choice of corner from membership in the middle box.",
        H("Distances and corners in products of four-cycles"),
        Blocks(
            Node("coordinates", "gray", "The two binary words", DescribeRole.Definition,
                Equal(Fun("gray", X), Pair(G(X), Diff(X))),
                "On any index set I, write each digit as 2g+p with g and p bits. "
                + "The second word d is the exclusive disjunction of g and p. "
                + "In cyclic order the two-bit labels are 00, 01, 11, 10. "
                + "Taking the exclusive disjunction of g and d recovers p, giving a bijection."),
            Node("distance", "lee", "Length along the cycles", DescribeRole.Definition,
                Equal(Lee(X, Y), Seq(new Formula.Subscript(Sum, Seq(I, Sp, InMacro, Sp, F.Id("I"))),
                    Sp, Fun("min", Gap, Seq(D(4), Sp, Minus, Sp, Gap)))),
                "For finite I, take the absolute difference of the integer representatives on each axis. "
                + "The two paths around that cycle have lengths equal to the difference and its complement to four."),
            Node("rotation", "turn", "A simultaneous quarter turn", DescribeRole.Definition,
                Equal(Fun("turn", X), Fun("mod", Seq(X, Sp, Plus, Sp, D(3)), D(4))),
                "Add three modulo four in every coordinate, so that zero moves to three."),
            Node("isometry", "gray_distance", "Lee distance as two Hamming distances", DescribeRole.Theorem,
                Equal(Lee(X, Y), Seq(Fun("H", G(X), G(Y)), Sp, Plus, Sp, Fun("H", Diff(X), Diff(Y)))),
                "For any two words on a finite set I, H counts the positions where its arguments differ. "
                + "Equal digits contribute zero, cyclic neighbors contribute one, and opposite digits "
                + "contribute two. Summation over I separates the two binary contributions."),
            Node("action", "gray_turn", "The turn in binary coordinates", DescribeRole.Theorem,
                Equal(Fun("gray", Turn(X)), Pair(Seq(Neg, Sp, Diff(X)), G(X))),
                "At each coordinate the old high bit becomes the new discrepancy, "
                + "and the complement of the old discrepancy becomes the new high bit."),
            Node("diagonal", "turn_geometry", "The image of the diagonal", DescribeRole.Theorem,
                new Formula.Aligned([
                    Seq(Open, Forall, Sp, OpenBracket, Fun("Fintype", Index), CloseBracket, Sp,
                        Bound(Y, Fun("Fin", D(4))), Comma, Sp, Equal(Lee(Turn(X), Turn(Y)), Lee(X, Y)), Close, Sp, Land),
                    Seq(Open, Open, Forall, Sp, I, Colon, Sp, Index, Comma, Sp, D(2), Sp, Leq, Sp, At(Turn(X)), Close,
                        Sp, Iff, Sp, Open, Forall, Sp, I, Colon, Sp, Index, Comma, Sp, Equal(At(G(X)), At(Fun("p", X))), Close, Close)
                ]),
                "For any index type I, all turned digits are at least two exactly when the two original "
                + "bits agree at every index. When I is finite, complementing both arguments preserves "
                + "their Hamming distance and exchanging the two distances preserves the sum."),
            Node("intersection", "middle_corner", "One point for each orientation", DescribeRole.Theorem,
                Seq(Open, Open, Forall, Sp, I, Colon, Sp, Index, Comma, Sp, D(1), Sp, Leq, Sp, At(X), Sp, Leq, Sp, D(2),
                    Close, Sp, Land, Sp, Equal(G(X), F.Id("s")), Close, Sp, Iff, Sp,
                    Forall, Sp, I, Colon, Sp, Index, Comma, Sp, Equal(At(X), Seq(D(1), Sp, Plus, Sp, At(F.Id("s"))))),
                "Choose any binary word s on I, interpreting each bit as zero or one. "
                + "The middle box allows digits one and two. Within this pair the high bit "
                + "specifies the digit uniquely. This also holds on an empty or infinite index set."))));

    private static DocumentBlock Node(string id, string name, string title, DescribeRole role,
        Formula statement, string explanation) =>
        Describe.Lean(DescribeId.Create("gray-" + id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.FromAuthor(Disp(Closed(name, statement))), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);

    private static Formula Index => F.Id("I");
    private static Formula Bound(Formula variable, Formula codomain) =>
        Seq(Open, variable, Colon, Sp, Index, Sp, To, Sp, codomain, Close);

    private static Formula Closed(string name, Formula body)
    {
        Formula digits = Fun("Fin", D(4));
        Formula start = Seq(Forall, Sp, Open, Index, Colon, Sp, Operatorname, Grp(F.Id("Type")), Close);
        Formula x = Bound(X, digits);
        Formula binders = name switch
        {
            "lee" or "gray_distance" => Seq(start, Sp, OpenBracket,
                Fun("Fintype", Index), CloseBracket, Sp, x, Sp, Bound(Y, digits)),
            "middle_corner" => Seq(start, Sp, x, Sp, Bound(F.Id("s"), Seq(Operatorname, Grp(F.Id("Bool"))))),
            _ => Seq(start, Sp, x)
        };
        return Seq(binders, Comma, Sp, body);
    }

    private static Formula X => F.Id("x");
    private static Formula Y => F.Id("y");
    private static Formula I => F.Id("i");
    private static Formula Gap => Seq(Lvert, Sp, At(X), Sp, Minus, Sp, At(Y), Sp, Rvert);
    private static Formula Fun(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula At(Formula word) => new Formula.Subscript(word, I);
    private static Formula G(Formula word) => Fun("g", word);
    private static Formula Diff(Formula word) => Fun("d", word);
    private static Formula Turn(Formula word) => Fun("turn", word);
    private static Formula Lee(Formula x, Formula y) => Fun("L", x, y);
    private static Formula Equal(Formula x, Formula y) => Seq(x, Sp, Eq, Sp, y);
    private static Formula Pair(Formula x, Formula y) => Seq(Open, x, Comma, Sp, y, Close);
}
