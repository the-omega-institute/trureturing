using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.DomaticGame;

internal sealed class EnglishSwanDomaticDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphGames/englishswan2026domatic");
    private static readonly Formula Graph = F.Id("G");
    private static readonly Formula Vertices = F.Id("V");
    private static readonly Formula Starter = F.Id("X");
    private static readonly Formula Palette = F.Id("k");
    private static readonly Formula Colors = F.Id("C");
    private static readonly Formula Board = F.Id("p");
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Alice = Name("Player", "alice");
    private static readonly Formula Bob = Name("Player", "bob");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Changing the starter changes the domatic game number by at most one.",
        H("Changing the starter in the domatic game"),
        Blocks(
            Definition("player", "Player", "Players",
                Seq(Name("Player"), Colon, Sp, Name("Type")),
                "Player is the inductive type with the two constructors Player.alice and Player.bob."),
            Definition("other-player", "other", "The opposite player",
                new Formula.Aligned([
                    Equal(Apply(Name("Player", "other"), Alice), Bob),
                    Equal(Apply(Name("Player", "other"), Bob), Alice)]),
                "Player.other swaps the two constructors."),
            Definition("board", "Board", "Partial boards",
                All(Seq(Vertices, Sp, Colors), Name("Type"),
                    Equal(Call("Board", Vertices, Colors),
                        new Formula.TypeArrow(Vertices, Call("Option", Colors)))),
                "At a vertex, none means uncolored and some c records the assigned color c."),
            Definition("wins", "Wins", "Winning from a partial board",
                ForGraph(All(Colors, Name("Type"), All(Starter, Name("Player"),
                    All(Board, Call("Board", Vertices, Colors), new Formula.Logic(
                        Call("Wins", Graph, Starter, Board), FormulaLogicOperator.Iff,
                        Call("WinsIn", Graph, Apply(Name("Finset", "card"), Call("uncolored", Board)),
                            Starter, Board)))))),
                "The function uncolored filters the finite vertex set for entries equal to none. "
                + "WinsIn recurses on the resulting count. At zero moves it requires, for every vertex "
                + "and color, a vertex in that closed neighborhood assigned that color. With n + 1 "
                + "moves, Alice needs an uncolored vertex and a color whose assignment gives a win "
                + "with n moves and Bob to play. Bob's clause requires a win with n moves and Alice "
                + "to play after every assignment of a color to an uncolored vertex. An assignment "
                + "updates the chosen entry to some c and leaves the other entries as they were. "
                + "The owner exposes WinsIn, Covered, empty, place and uncolored for proofs that "
                + "compute small games or reason about partially played games."),
            Definition("wins-from-start", "WinsFromStart", "Winning from the empty board",
                ForGraph(All(Starter, Name("Player"), All(Colors, Name("Type"), new Formula.Logic(
                    Call("WinsFromStart", Graph, Starter, Colors), FormulaLogicOperator.Iff,
                    Call("Wins", Graph, Starter,
                        Parenthesized(Seq(F.Id("v"), Sp, Mapsto, Sp, Name("none")))))))),
                "The third argument of WinsFromStart is the palette type C. The board supplied to Wins "
                + "has type Board V C and is none at every vertex. Both winning predicates use decidable "
                + "equality and a finite vertex type."),
            Definition("domatic-game-number", "domaticGameNumber", "The winning palette maximum",
                ForNonemptyGraph(All(Starter, Name("Player"), Equal(
                    Call("domaticGameNumber", Graph, Starter), Seq(Max, Sp, OpenBrace,
                        Seq(Palette, Sp, InMacro, Sp, Nat, Sp, Mid, Sp,
                            new Formula.Relation(D(0), FormulaRelationOperator.LessThan, Palette), Sp, Land, Sp,
                            new Formula.Relation(Palette, FormulaRelationOperator.LessThanOrEqual,
                                Apply(Name("Fintype", "card"), Vertices)), Sp, Land, Sp,
                            Call("WinsFromStart", Graph, Starter, Call("Fin", Palette))),
                        CloseBrace)))),
                "Lean takes the maximum of the finite set obtained by filtering the range from zero "
                + "through the vertex count for positive winning sizes. One color always wins. Each "
                + "closed neighborhood in a winning full coloring contains a distinct vertex for "
                + "each color, so the vertex count bounds every winning palette size. "
                + "The theorem domaticGameNumber_wins supplies a positive winning maximum, and "
                + "le_domaticGameNumber compares any positive winning palette to that maximum."),
            Describe.Lean(DescribeId.Create("opposite-starter-transfer"),
                DeclarationHandle.Create(Owner + "transfer"), H("Transfer across starters"),
                StatementSource.FromAuthor(Disp(ForNonemptyGraph(All(Palette, Nat, new Formula.Logic(
                    new Formula.Relation(D(0), FormulaRelationOperator.LessThan, Palette),
                    FormulaLogicOperator.Implies, All(Starter, Name("Player"), new Formula.Logic(
                        Call("WinsFromStart", Graph, Starter, Call("Fin", Add(Palette, D(1)))),
                        FormulaLogicOperator.Implies,
                        Call("WinsFromStart", Graph, Apply(Name("Player", "other"), Starter),
                            Call("Fin", Palette))))))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("In an auxiliary game with one extra color, relabel Alice's opening "
                        + "color to the extra color when she starts. When Bob starts, use a legal opening "
                        + "in the extra color. The real game starts with the player now due in the auxiliary "
                        + "game. Its blank vertices are the auxiliary blanks together with one special "
                        + "vertex, which carries the extra color in the auxiliary game.")),
                    Paragraph(Text("Follow auxiliary Alice's vertex, copying its color when retained. "
                        + "When she uses the extra color, play the fixed real color 0 in Fin k, which exists "
                        + "because k is positive. Copy Bob's move away from the special vertex. If he colors "
                        + "it while auxiliary play is still active, give a fresh auxiliary blank the extra "
                        + "color and designate it special. Every retained auxiliary color class stays inside "
                        + "the corresponding real color class. At the end of auxiliary play, only the special "
                        + "vertex remains blank in the real game. The final assignment preserves the witnesses."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("english-swan-conjecture-eight"),
                DeclarationHandle.Create(Owner + "conjecture_3_8"), H("The starter difference is at most one"),
                StatementSource.FromAuthor(Disp(ForNonemptyGraph(new Formula.Relation(
                    Apply(Name("Nat", "dist"),
                        Call("domaticGameNumber", Graph, Alice), Call("domaticGameNumber", Graph, Bob)),
                    FormulaRelationOperator.LessThanOrEqual, D(1))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("English and Swan state Conjecture 3.8 in Section 3.2, page 12 of "
                        + "arXiv:2603.13522v1, “For all graphs "), Math(Graph), Text(", "),
                        Math(ConjectureBound()), Text(".”")),
                    Paragraph(Text("Lean uses nonempty finite simple graphs. The paper's A and B are "
                        + "Player.alice and Player.bob. Palette sizes are represented by Fin k and "
                        + "the two maxima by domaticGameNumber. Nat.dist is the absolute difference "
                        + "of those natural numbers.")),
                    Paragraph(Text("Apply the transfer to the maximum for each starter if it is at least "
                        + "two. When the maximum is one, the other starter already wins with one color. "
                        + "The two one-sided bounds give the displayed distance inequality."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("english-swan-domatic-game-starter"),
                    ResolutionKind.Proved))),
        [DocumentEdge.Dependency.Create(GidRef.Create(
            "D5/S3/Combinatorics/Graph/BalancedDoubleStars/ChuetSplitDomatic"))]));

    private static DocumentBlock Definition(string id, string declaration, string title,
        Formula formula, string prose) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula ConjectureBound()
    {
        return new Formula.Relation(
            new Formula.Absolute(Subtract(
                PaperDomaticNumber(F.Id("A")), PaperDomaticNumber(F.Id("B")))),
            FormulaRelationOperator.LessThanOrEqual, D(1));
    }

    private static Formula PaperDomaticNumber(Formula player) =>
        Seq(new Formula.Subscript(Name("dom"), F.Id("g")),
            Parenthesized(Seq(Graph, Comma, Sp, player)));

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static Formula ForNonemptyGraph(Formula body) =>
        ForGraph(Seq(OpenBracket, Call("Nonempty", Vertices), CloseBracket, Sp, body));

    private static Formula ForGraph(Formula body) =>
        All(Vertices, Name("Type"), Seq(
            OpenBracket, Call("DecidableEq", Vertices), CloseBracket, Sp,
            OpenBracket, Call("Fintype", Vertices), CloseBracket, Sp,
            All(Graph, Call("SimpleGraph", Vertices), body)));

    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, variable, Colon, Sp, type, Comma, Sp, body);

    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Name(string prefix, string name) =>
        Seq(Operatorname, Grp(F.Id(prefix), Dot, F.Id(name)));

    private static Formula Apply(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);

    private static Formula Call(string name, params Formula[] args) =>
        Apply(Name(name), args);
}
