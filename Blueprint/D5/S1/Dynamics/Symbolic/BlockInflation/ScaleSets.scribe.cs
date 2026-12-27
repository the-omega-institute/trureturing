using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic.BlockInflation;

internal sealed class ScaleSetsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets.";

    private static readonly LibraryNoteRef CoarseGraining =
        LibraryNoteRef.Create("D5/L/ConceptDynamics/israeligoldenfeld2006coarsegraining");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a rule on block-inflated configurations, the scales at which b steps commute with inflation are "
            + "1 alone, the powers of one integer, or contain two multiplicatively independent integers.",
        H("The Scales at Which a Local Rule Looks the Same"),
        Blocks(
            Paragraph(Text("Take a black and white picture on the integer lattice and enlarge it: every cell is replaced "
                + "by a square block of side b with the same colour. Let a rule act on pictures, one step at a "
                + "time. A rule looks the same at the scale b when it does not matter whether one step is made "
                + "first and the result is enlarged, or the picture is enlarged first and b steps are made. The "
                + "enlarged picture gets b steps because its details are b times as large.")),
            Paragraph(Text("Moving the whole picture by one cell passes this test for every b: after b steps the enlarged "
                + "picture has moved by b cells, which is one cell before the enlargement. Exchanging black and "
                + "white in every cell passes it exactly for odd b, because b exchanges must have the effect of "
                + "one. The rule that replaces every cell of a line by the sum modulo 2 of itself and its right "
                + "neighbour passes it for the powers of 2 and for no other b.")),
            Paragraph(Text("These three behaviours are typical. The set of all scales of a rule is closed under products "
                + "and under quotients, and this leaves three possible shapes. Nothing is assumed about the "
                + "alphabet or about the locality of the rule.")),
            Definition("block-inflation", "inflate", "Block inflation",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, F.Id("V"), Comma, Sp, F.Id("A"), Colon, Sp, Op("Type"), Comma, Sp, SemiSpace,
                        F.Id("b"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace, F.Id("x"), Colon, Sp, F.Id("V"), Sp, To,
                        Sp, F.Id("A"), Comma, Sp, SemiSpace, F.Id("v"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, Quad,
                        Sp, F.Id("I"), Underscore, F.Id("b"), Open, F.Id("x"), Close, Open, F.Id("v"), Close, Eq,
                        F.Id("x"), Open, Lfloor, Sp, F.Id("v"), Slash, F.Id("b"), Sp, Rfloor, Close))),
                AssessedProvenance.FromRepo(),
                "The lattice V is the integers or a power of the integers. The quotient v / b is rounded down, in "
                + "every coordinate separately. So all b cells of an interval that starts at a multiple of b, and all "
                + "cells of a cube with side b, get one and the same symbol."),
            Definition("scale-law", "ScaleLaw", "The scale law",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, F.Id("V"), Comma, Sp, F.Id("A"), Colon, Sp, Op("Type"), Comma, Sp, SemiSpace,
                        F.Id("F"), Colon, Sp, Open, F.Id("V"), Sp, To, Sp, F.Id("A"), Close, Sp, To, Sp, Open,
                        F.Id("V"), Sp, To, Sp, F.Id("A"), Close, Comma, Sp, SemiSpace, F.Id("b"), Sp, InMacro, Sp, N,
                        Comma),
                    Seq(Quad, Sp, Fn("ScaleLaw", F.Id("F"), F.Id("b")), Sp, Leftrightarrow, Sp, Forall, Sp, F.Id("x"),
                        Colon, Sp, F.Id("V"), Sp, To, Sp, F.Id("A"), Comma, Sp, SemiSpace, F.Id("F"), Caret,
                        F.Id("b"), Open, F.Id("I"), Underscore, F.Id("b"), Open, F.Id("x"), Close, Close, Eq,
                        F.Id("I"), Underscore, F.Id("b"), Open, F.Id("F"), Open, F.Id("x"), Close, Close))),
                AssessedProvenance.FromRepo(CoarseGraining),
                "The power of F is the iterate: F is applied b times. The law at b = 1 holds for every rule.",
                "In the coarse graining of cellular automata studied by Israeli and Goldenfeld, blocks of cells are "
                + "projected to single cells, and several steps of one automaton have to match one step of another. "
                + "Here the comparison goes in the opposite direction, from single cells to blocks, and the rule is the "
                + "same on both sides."),
            Definition("multiplicative-independence", "MultIndep", "Multiplicative independence",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Sp, InMacro, Sp, N, Comma, Sp, Quad, Sp,
                        Fn("MultIndep", F.Id("a"), F.Id("b")), Sp, Leftrightarrow, Sp, Forall, Sp, F.Id("m"), Comma,
                        Sp, F.Id("n"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace, F.Id("a"), Caret, F.Id("m"), Eq,
                        F.Id("b"), Caret, F.Id("n"), Sp, Rightarrow, Sp, F.Id("m"), Eq, D(0), Sp, Land, Sp, F.Id("n"),
                        Eq, D(0)))),
                AssessedProvenance.FromRepo(),
                "The integers 2 and 3 are multiplicatively independent, and so are 2 and 6. The integers 4 and 8 are "
                + "not, because the third power of 4 is the second power of 8."),
            Definition("block-lattices", "IsBlockLattice", "Lattices with blocks",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, F.Id("V"), Colon, Sp, Op("Type"), Comma, Sp, Quad, Sp,
                        Fn("IsBlockLattice", F.Id("V")), Sp, Leftrightarrow),
                    Seq(Quad, Sp, Open, Forall, Sp, F.Id("v"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, SemiSpace,
                        F.Id("b"), Comma, Sp, F.Id("c"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace, Lfloor, Sp, Lfloor,
                        Sp, F.Id("v"), Slash, F.Id("b"), Sp, Rfloor, Sp, Slash, F.Id("c"), Sp, Rfloor, Sp, Eq, Lfloor,
                        Sp, F.Id("v"), Slash, Open, F.Id("b"), Sp, Cdot, Sp, F.Id("c"), Close, Sp, Rfloor, Close),
                    Seq(Quad, Sp, Land, Sp, Open, Forall, Sp, F.Id("v"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp,
                        SemiSpace, F.Id("b"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace, D(1), Sp, Leq, Sp, F.Id("b"),
                        Sp, Rightarrow, Sp, Exists, Sp, F.Id("w"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, SemiSpace,
                        Lfloor, Sp, F.Id("w"), Slash, F.Id("b"), Sp, Rfloor, Sp, Eq, F.Id("v"), Close))),
                AssessedProvenance.FromRepo(),
                "Two facts about rounded division are used. Division by b and then by c is division by the product, "
                + "so an enlargement by c followed by an enlargement by b is an enlargement by the product. Every cell "
                + "of the original picture has a block that is not empty, so the original picture can be read off from "
                + "the enlarged one. Both facts hold for the integers and for every power of the integers, finite or "
                + "infinite."),
            Definition("set-of-scales", "scaleSet", "The set of scales",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, F.Id("V"), Comma, Sp, F.Id("A"), Colon, Sp, Op("Type"), Comma, Sp, SemiSpace,
                        F.Id("F"), Colon, Sp, Open, F.Id("V"), Sp, To, Sp, F.Id("A"), Close, Sp, To, Sp, Open,
                        F.Id("V"), Sp, To, Sp, F.Id("A"), Close, Comma, Sp, SemiSpace,
                        Fn("IsBlockLattice", F.Id("V")), Sp, Rightarrow),
                    Seq(Quad, Sp, F.Id("S"), Open, F.Id("F"), Close, Eq, OpenBrace, F.Id("b"), Sp, InMacro, Sp, N, Sp,
                        Mid, Sp, D(1), Sp, Leq, Sp, F.Id("b"), Sp, Land, Sp, Fn("ScaleLaw", F.Id("F"), F.Id("b")),
                        CloseBrace))),
                AssessedProvenance.FromRepo(),
                "The set contains 1 and is closed under multiplication: b steps on the enlarged picture imitate one "
                + "step, so b c steps imitate c steps, and c steps on a picture that is itself enlarged by c imitate "
                + "one step."),
            Theorem("products-and-quotients-of-scales", "mul_mem_scaleSet_iff", "Products and quotients of scales",
                Rows(
                    Seq(Forall, Sp, F.Id("V"), Comma, Sp, F.Id("A"), Colon, Sp, Op("Type"), Comma, Sp, SemiSpace,
                        F.Id("F"), Colon, Sp, Open, F.Id("V"), Sp, To, Sp, F.Id("A"), Close, Sp, To, Sp, Open,
                        F.Id("V"), Sp, To, Sp, F.Id("A"), Close, Comma, Sp, SemiSpace,
                        Fn("IsBlockLattice", F.Id("V")), Sp, Rightarrow),
                    Seq(Quad, Sp, Forall, Sp, F.Id("b"), Comma, Sp, F.Id("c"), Sp, InMacro, Sp, N, Comma, Sp,
                        SemiSpace, F.Id("b"), Sp, InMacro, Sp, F.Id("S"), Open, F.Id("F"), Close, Sp, Rightarrow, Sp,
                        Open, F.Id("b"), Sp, Cdot, Sp, F.Id("c"), Sp, InMacro, Sp, F.Id("S"), Open, F.Id("F"), Close,
                        Sp, Leftrightarrow, Sp, F.Id("c"), Sp, InMacro, Sp, F.Id("S"), Open, F.Id("F"), Close, Close)),
                AssessedProvenance.FromRepo(),
                "If b and b c are scales, then c is a scale. Enlarge the picture by c and then by b. Making b c steps "
                + "gives the same result as making c steps between the two enlargements, because b is a scale, and also "
                + "the result of one step before both enlargements, because b c is a scale. Enlargement by b is "
                + "injective, so the two pictures before it are equal, and this is the law at c."),
            Theorem("shape-of-the-set-of-scales", "scaleSet_trichotomy", "Three shapes of the set of scales",
                Rows(
                    Seq(Forall, Sp, F.Id("V"), Comma, Sp, F.Id("A"), Colon, Sp, Op("Type"), Comma, Sp, SemiSpace,
                        F.Id("F"), Colon, Sp, Open, F.Id("V"), Sp, To, Sp, F.Id("A"), Close, Sp, To, Sp, Open,
                        F.Id("V"), Sp, To, Sp, F.Id("A"), Close, Comma, Sp, SemiSpace,
                        Fn("IsBlockLattice", F.Id("V")), Sp, Rightarrow),
                    Seq(Quad, Sp, F.Id("S"), Open, F.Id("F"), Close, Eq, OpenBrace, D(1), CloseBrace),
                    Seq(Quad, Sp, Lor, Sp, Open, Exists, Sp, F.Id("g"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace,
                        D(2), Sp, Leq, Sp, F.Id("g"), Sp, Land, Sp, F.Id("S"), Open, F.Id("F"), Close, Eq, OpenBrace,
                        F.Id("g"), Caret, F.Id("k"), Sp, Mid, Sp, F.Id("k"), Sp, InMacro, Sp, N, CloseBrace, Close),
                    Seq(Quad, Sp, Lor, Sp, Open, Exists, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Sp, InMacro, Sp,
                        F.Id("S"), Open, F.Id("F"), Close, Comma, Sp, SemiSpace, D(2), Sp, Leq, Sp, F.Id("a"), Sp,
                        Land, Sp, D(2), Sp, Leq, Sp, F.Id("b"), Sp, Land, Sp, Fn("MultIndep", F.Id("a"), F.Id("b")),
                        Close)),
                AssessedProvenance.FromRepo(),
                "Suppose that there is a scale larger than 1 and that no two scales are multiplicatively independent. "
                + "Let g be the smallest scale larger than 1, and let b be any scale. Divide b by the largest power of "
                + "g that does not exceed it. Some power of this quotient is an integer, since b and g have a common "
                + "power, so the quotient itself is an integer. By the previous theorem it is a scale. It is smaller "
                + "than g, so it is 1, and b is a power of g.",
                "The sum modulo 2 of a cell and its right neighbour has the second shape with g = 2. Shifts have the "
                + "third shape. A rule of the third shape is much more restricted than the definition shows: for two "
                + "colours on the line, two independent scales already force one of a few explicit rules.")),
        []));

    private static DocumentBlock Definition(string id, string name, string title, StatementSource source,
        AssessedProvenance provenance, params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title), source,
            provenance, Blocks([.. prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance,
            Blocks([.. prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Theorem);

    private static Formula Rows(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Op(name), [.. arguments]);
}
