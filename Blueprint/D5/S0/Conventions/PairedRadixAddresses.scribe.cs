using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Conventions;

internal sealed class PairedRadixAddressesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Conventions/PairedRadixAddresses.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Paired radix addresses and the support of the coordinate projection.",
        H("Paired Radix Addresses"),
        Blocks(
            Paragraph(Text("A word in base b consists of three digits in increasing significance. "
                + "The input is written i and the output o. Subscripts x, y and z name the "
                + "three digit positions. An address on either scale is taken as its natural value.")),
            Node("address_formulas", "Two positional encodings and their equality condition", Addresses(),
                "Both maps are equivalences from pairs of words to the finite address interval. "
                + "The flat address uses the input and output as two blocks. The interleaved "
                + "address puts the input and output of each axis next to each other. "
                + "Comparing the six positions gives the displayed equality condition."),
            Node("interleaved_has_adjacent_ones", "Complementary pairs force adjacent ones",
                Adjacency(),
                "Each of the two low axes contributes a complementary pair of base-four digits. "
                + "Of the four possible nibbles, only nine has no internal adjacent ones. Two nines "
                + "have adjacent ones at their join. The seven low positions of the adjacency "
                + "mask are independent of the remaining digits."),
            Paragraph(Text("At radix four the input and output each have 64 values. "
                + "Write their natural indices as i and o. The flat address is i + 64 o. "
                + "For the complementary six-bit case i + o = 63, the low block is "
                + "the bitwise complement of the high block. The existing theorem "
                + "D5/S0/Automata/ComplementaryBitBlocks.no11_complementary_append_iff_parity "
                + "says that for the concatenation to satisfy No-11, both blocks must alternate "
                + "and an even block length requires "
                + "the high block to end in zero. At length six this forces o = 42 and i = 21, "
                + "with flat address 0xA95. The three base-four digits of i are all one, "
                + "and those of o are all two. The interleaved formula gives 0x999, "
                + "whose adjacent-ones mask is 0x088. More generally i + o = 63 "
                + "forces each pair of base-four digits to sum to three by the absence of carries. "
                + "The preceding two-axis theorem therefore excludes every complementary "
                + "interleaved address from the No-11 condition. "
                + "The same pair of coordinates can have different outcomes in the adjacent-bit test.")),
            Paragraph(Text("For base four, a matrix-unit coordinate is diagonal if each digit is zero "
                + "or three. The block function selects input and output by their diagonal flags. "
                + "The projection D zeros the off-diagonal coordinates. The set S contains "
                + "exactly the pairs consisting of a diagonal coordinate taken twice.")),
            Node("block_partition", "Unique block membership and exact block sizes", Partition(),
                "Each word has one diagonal flag. Independent choices of the input and output "
                + "give the product of their two class sizes. There are eight diagonal words "
                + "and fifty-six others. With the input flag first, the diagonal-to-diagonal, "
                + "off-diagonal-to-diagonal, diagonal-to-off-diagonal, and off-diagonal-to-off-diagonal "
                + "blocks have sizes 64, 448, 448, and 3136."),
            Node("dephase_support", "Eight coefficients survive the projection", Support(),
                "Here the coefficients are natural numbers. Each diagonal basis vector maps to itself. Each off-diagonal basis vector maps "
                + "to zero. The eight surviving coefficients all equal one."),
            Node("dephase_projection", "Idempotence and failure of left inversion", Projection(),
                "Applying the projection twice erases the same coordinates. A vector supported on "
                + "one erased coordinate with a nonzero coefficient maps to the same vector as zero."),
            Paragraph(Text("The squaring recurrence for the sequence 2 raised to the power 2 "
                + "raised to n follows from the natural-number exponent law. Its first four "
                + "values are 2, 4, 16, and 256. The adjacent-bit and projection conclusions "
                + "above use the three-axis coordinate convention, and their physical realization "
                + "and implementation properties require separate premises.")))));

    private static DocumentBlock.Describe Node(string name, string title, Formula formula, string commentary) =>
        Describe.Lean(DescribeId.Create("paired-radix-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(commentary))), DescribeRole.Theorem);

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Bool => F.Id("Bool");
    private static Formula S => F.Id("S");
    private static Formula P(Formula f) => Seq(Open, f, Close);
    private static Formula Pair(Formula a, Formula b) => P(Seq(a, Comma, Sp, b));
    private static Formula Apply(Formula name, params Formula[] args) => new Formula.Apply(name, [..args]);
    private static Formula Call(string name, params Formula[] args) =>
        Apply(Seq(Operatorname, Grp(F.Id(name))), args);
    private static Formula Word(Formula b) => Call("Word", b);
    private static Formula Flat(Formula b, Formula i, Formula o) => Call("flat", b, Pair(i, o));
    private static Formula Interleaved(Formula b, Formula i, Formula o) => Call("interleaved", b, Pair(i, o));
    private static Formula Block(Formula a, Formula b) => Call("block", a, b);
    private static Formula Proj(Formula f, Formula o) => Apply(F.Id("D"), f, o);
    private static Formula Digit(Formula w, string axis) => Seq(w, Underscore, Grp(F.Id(axis)));
    private static Formula Add(Formula a, Formula b) => Seq(a, Sp, Plus, Sp, b);
    private static Formula Mul(Formula a, Formula b) => Seq(a, Sp, Times, Sp, b);
    private static Formula Pow(Formula a, byte n) => Seq(a, Caret, Grp(D(n)));
    private static Formula TypeArrow(Formula a, Formula b) => Seq(a, Sp, To, Sp, b);
    private static Formula E(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Mem(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula Both(Formula a, Formula b) => new Formula.Logic(P(a), FormulaLogicOperator.And, P(b));
    private static Formula IffOf(Formula a, Formula b) => new Formula.Logic(P(a), FormulaLogicOperator.Iff, P(b));
    private static Formula Then(Formula a, Formula b) => new Formula.Logic(P(a), FormulaLogicOperator.Implies, P(b));
    private static Formula Bind(Formula x, Formula t) => P(Seq(x, Sp, Colon, Sp, t));
    private static Formula All(Formula x, Formula t, Formula body) => Seq(Forall, Sp, Bind(x, t), Comma, Sp, body);
    private static Formula Any(Formula x, Formula t, Formula body) => Seq(Exists, Sp, Bind(x, t), Comma, Sp, body);
    private static Formula If(Formula condition, Formula yes, Formula no) =>
        Seq(Call("if", P(condition)), Sp, Call("then", yes), Sp, Call("else", no));

    private static Formula Addresses()
    {
        var b = F.Id("b"); var i = F.Id("i"); var o = F.Id("o");
        var flat = Flat(b, i, o);
        var interleaved = Interleaved(b, i, o);
        Formula Read(Formula w) => Add(Add(Digit(w, "x"), Mul(b, Digit(w, "y"))),
            Mul(Pow(b, 2), Digit(w, "z")));
        Formula Axis(string axis) => P(Add(Digit(i, axis), Mul(b, Digit(o, axis))));
        var flatFormula = E(flat, Add(Read(i), Mul(Pow(b, 3), P(Read(o)))));
        var axisFormula = E(interleaved, Add(Add(Axis("x"), Mul(Pow(b, 2), Axis("y"))),
            Mul(Pow(b, 4), Axis("z"))));
        var equality = IffOf(E(flat, interleaved), Both(E(Digit(i, "y"), Digit(i, "z")),
            Both(E(Digit(i, "z"), Digit(o, "x")), E(Digit(o, "x"), Digit(o, "y")))));
        return All(b, Nat, All(i, Word(b), All(o, Word(b), Both(flatFormula, Both(axisFormula, equality)))));
    }

    private static Formula Adjacency()
    {
        var i = F.Id("i"); var o = F.Id("o"); var t = F.Id("t");
        var address = Add(Interleaved(D(4), i, o), Mul(D(4,0,9,6), t));
        var adjacent = Seq(Call("land", address, Call("shiftRight", address, D(1))), Sp, Neq, Sp, D(0));
        return All(i, Word(D(4)), All(o, Word(D(4)), All(t, Nat,
            Then(Both(E(Add(Digit(i, "x"), Digit(o, "x")), D(3)),
                      E(Add(Digit(i, "y"), Digit(o, "y")), D(3))), adjacent))));
    }

    private static Formula Partition()
    {
        var p = F.Id("p"); var a = F.Id("a"); var b = F.Id("b"); var f = F.Id("f");
        Formula Count(Formula d) => P(If(E(d, F.Id("true")), D(8), D(5,6)));
        return Both(All(p, Mul(Word(D(4)), Word(D(4))), Call("ExistsUnique",
                P(Seq(Bind(f, Mul(Bool, Bool)), Sp, Mapsto, Sp,
                    Mem(p, Block(Seq(f, Dot, D(1)), Seq(f, Dot, D(2)))))))),
            All(a, Bool, All(b, Bool, E(Call("card", Block(a, b)), Mul(Count(a), Count(b))))));
    }

    private static Formula Support()
    {
        var i = F.Id("i"); var o = F.Id("o"); var w = F.Id("w");
        var basis = Seq(Bind(w, Word(D(4))), Sp, Mapsto, Sp, If(E(i, w), D(1), D(0)));
        return Both(E(Call("card", S), D(8)),
            Both(Seq(S, Sp, Subseteq, Sp, Block(F.Id("true"), F.Id("true"))),
                All(i, Word(D(4)), All(o, Word(D(4)),
                    E(Proj(P(basis), o), If(Mem(Pair(i, o), S), D(1), D(0)))))));
    }

    private static Formula Projection()
    {
        var a = F.Id("a"); var type = F.Id("A"); var m = F.Id("m"); var r = F.Id("r");
        var map = TypeArrow(Word(D(4)), type);
        var d = F.Id("D");
        var idempotent = All(m, map, E(Apply(d, Apply(d, m)), Apply(d, m)));
        var inverse = Any(r, TypeArrow(P(map), P(map)), All(m, map, E(Apply(r, Apply(d, m)), m)));
        return Seq(Forall, Sp, Bind(type, F.Id("Type")), Sp, OpenBracket, Call("Zero", type), CloseBracket,
            Comma, Sp, All(a, type,
                Then(Seq(a, Sp, Neq, Sp, D(0)), Both(idempotent, Seq(Neg, Sp, P(inverse))))));
    }
}
