using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.CellNetworks;

internal sealed class HiddenRotationsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ObserverMemory/CellNetworks/HiddenRotations.";
    private static readonly LibraryNoteRef SignedGraphs =
        LibraryNoteRef.Create("D5/L/ConceptDynamics/zaslavsky2012petersen");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In a connected network of cells with three axes the axes can be turned while all cells stay in "
        + "place exactly if every closed walk passes an even number of transpositions; then there are exactly "
        + "three such symmetries, the identity included.",
        H("Turning the axes without moving the cells"),
        Blocks(
            Paragraph(
                Text("The axes of a cell are numbered by "),
                M(F.Id("k"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Slash, F.Id("d")),
                Text(". For "),
                M(F.Id("d"), Sp, Geq, Sp, D(1)),
                Text(" there are "),
                M(F.Id("d")),
                Text(" axes, and for "),
                M(F.Id("d"), Eq, D(0)),
                Text(" there is one for every integer. The cell carries two public words "),
                M(F.Id("p")),
                Text(" and "),
                M(F.Id("n")),
                Text(", the previous one and the present one, with one bit on every axis, and a private word "),
                M(F.Id("u")),
                Text(" with one digit from "),
                M(OpenBrace, D(0), Comma, Sp, D(1), Comma, Sp, D(2), Comma, Sp, D(3), CloseBrace),
                Text(" on every axis. Bits are added modulo two, and digits are added bit by bit in binary, "
                    + "that is, by exclusive or. On this page there are three axes.")),
            Paragraph(
                Text("In a network the cells are the vertices of a graph. A cell reads the present public "
                    + "words of its neighbours, each through a permutation of the axes that belongs to the "
                    + "pair of cells, and adds them up. This sum is its field. The set of networks with the "
                    + "cells "),
                M(F.Id("V")),
                Text(" is written "),
                M(Op("Net"), Underscore, Grp(D(3)), Open, F.Id("V"), Close),
                Text("; a network "),
                M(F.Id("N"), Eq, Open, F.Id("G"), Comma, Sp, F.Id("s"), Close),
                Text(" consists of a graph "),
                M(F.Id("G")),
                Text(" on "),
                M(F.Id("V")),
                Text(" and of the couplings "),
                M(F.Id("s"), Underscore, Grp(F.Id("ij"))),
                Text(" for neighbours "),
                M(F.Id("i"), Sp, Sim, Sp, F.Id("j")),
                Text(". A relabelling "),
                M(F.Id("g"), Eq, Open, Pi, Comma, Sp, Tau, Close),
                Text(" in "),
                M(Op("Rel"), Underscore, Grp(D(3)), Open, F.Id("V"), Close),
                Text(" permutes the cells by "),
                M(Pi),
                Text(" and, at every cell "),
                M(F.Id("i")),
                Text(", the axes by "),
                M(Tau, Underscore, Grp(F.Id("i"))),
                Text(". It is a symmetry of "),
                M(F.Id("N")),
                Text(" if it commutes with the dynamics, and "),
                M(Op("Sym"), Open, F.Id("N"), Close),
                Text(" is the group of the symmetries. The rotation "),
                M(Rho, Underscore, Grp(F.Id("a"))),
                Text(" sends the axis "),
                M(F.Id("k")),
                Text(" to "),
                M(F.Id("k"), Plus, F.Id("a")),
                Text(".")),
            Paragraph(
                Text("A symmetry that leaves every cell in its place can only turn the axes of every cell "
                    + "cyclically, say the axes of the cell "),
                M(F.Id("i")),
                Text(" by "),
                M(F.Id("a"), Underscore, Grp(F.Id("i")), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Slash, D(3)),
                Text(". Such a symmetry cannot be seen in the arrangement of the cells, so it is called "
                    + "hidden. The condition of "),
                Ref("D5/S3/ObserverMemory/CellNetworks/Symmetries.mem_symmetries_iff"),
                Text(" relates the turns of neighbours. A coupling that is a cyclic rotation commutes with "
                    + "rotations, so both cells turn alike. A coupling that exchanges two axes inverts "
                    + "rotations, so the two cells turn in opposite directions.")),
            Paragraph(
                Text("Going around a closed walk, the direction changes once for every transposition. This "
                    + "gives a condition on closed walks. It is the condition of balance for signed graphs, "
                    + "which goes back to Harary; see "),
                Ref("D5/L/harary1953notion"),
                Text(".")),
            Definition("Balanced", "Balanced networks", BalancedFormula(), AssessedProvenance.FromLiterature(SignedGraphs),
                Paragraph(
                    Text("The set is counted with multiplicity: a pair of neighbours counts every time the "
                        + "walk steps from "),
                    M(F.Id("j")),
                    Text(" to "),
                    M(F.Id("k")),
                    Text(". The sign of a permutation of three axes is "),
                    M(Minus, D(1)),
                    Text(" exactly for the three transpositions."))),
            Definition("hiddenSymmetries", "Hidden symmetries", HiddenSymmetriesFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("These are the symmetries that move no cell. They form a subgroup."))),
            Definition("staggered", "Staggered rotations", StaggeredFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("No cell moves. The axes turn by "),
                    M(F.Id("a")),
                    Text(" at the cells of sign "),
                    M(D(1)),
                    Text(" and by "),
                    M(Minus, F.Id("a")),
                    Text(" at the cells of sign "),
                    M(Minus, D(1)),
                    Text("."))),
            Theorem("balanced_iff", "Balance is a choice of signs", BalancedIffFormula(), AssessedProvenance.FromLiterature(SignedGraphs),
                Paragraph(
                    Text("A network is balanced exactly if its cells can be given signs such that neighbours "
                        + "have equal signs across a rotation and opposite signs across a transposition.")),
                Paragraph(
                    Text("This is the balance theorem of Harary, cited in "),
                    Ref("D5/L/harary1953notion"),
                    Text(", in the form with signs of the vertices. It is also the case of the group "),
                    M(OpenBrace, D(1), Comma, Sp, Minus, D(1), CloseBrace),
                    Text(" in "),
                    Ref("D5/S3/ConceptDynamics/Gluing/ZigzagHolonomyCoboundaryCriterion.exists_potential_iff_closed_zigzag_holonomy_eq_one"),
                    Text(", which concerns elements of any group on the arrows of any directed graph, and it "
                        + "is derived from there. The step in between is short. In a balanced network the "
                        + "signs of "),
                    M(F.Id("s"), Underscore, Grp(F.Id("ij"))),
                    Text(" and "),
                    M(F.Id("s"), Underscore, Grp(F.Id("ji"))),
                    Text(" agree, since the walk from "),
                    M(F.Id("i")),
                    Text(" to "),
                    M(F.Id("j")),
                    Text(" and back is closed. So a path that uses some arrows backwards has the same sign "
                        + "as a walk in the network.")),
                Paragraph(
                    Text("If signs "),
                    M(Theta),
                    Text(" exist, then the signs of the couplings along a closed walk multiply to one. For "
                        + "the converse one chooses a cell in every connected component and gives every cell "
                        + "the product of the signs along a walk from there. Balance makes this independent "
                        + "of the walk."))),
            Theorem("exists_hidden_symmetry_iff", "When the axes can be turned in place", ExistsHiddenSymmetryIffFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A connected network has a hidden symmetry other than the identity exactly if every "
                        + "closed walk passes an even number of transpositions. In that case the hidden "
                        + "symmetries form a cyclic group of order three, and they are the staggered "
                        + "rotations for the signs of the previous theorem.")),
                Paragraph(
                    Text("The rotation at one cell determines the rotations at its neighbours, and by "
                        + "connectedness at all cells. This leaves at most three hidden symmetries. If one "
                        + "cell turns by "),
                    M(F.Id("a"), Sp, Neq, Sp, D(0)),
                    Text(", then every cell turns by "),
                    M(F.Id("a")),
                    Text(" or by "),
                    M(Minus, F.Id("a")),
                    Text(", and these two values are different. Comparing them with "),
                    M(F.Id("a")),
                    Text(" gives the signs "),
                    M(Theta),
                    Text(".")),
                Paragraph(
                    Text("Three cells in a triangle, coupled by transpositions, have no hidden symmetry, "
                        + "because the walk around the triangle passes three of them. On a square of four "
                        + "cells, coupled by transpositions, the axes can be turned."))),
            Theorem("uniform_rotation_mem_symmetries_iff", "When one rotation serves all cells", UniformRotationMemSymmetriesIffFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The axes of all cells can be turned by the same "),
                    M(F.Id("b"), Sp, Neq, Sp, D(0)),
                    Text(" exactly if there is no transposition between neighbours. The network need not be "
                        + "connected.")),
                Paragraph(
                    Text("Across a transposition neighbours have to turn by "),
                    M(F.Id("a")),
                    Text(" and by "),
                    M(Minus, F.Id("a")),
                    Text(", and "),
                    M(F.Id("a"), Sp, Neq, Sp, Minus, F.Id("a")),
                    Text(" in "),
                    M(Mathbb, Grp(F.Id("Z")), Slash, D(3)),
                    Text(" unless "),
                    M(F.Id("a"), Eq, D(0)),
                    Text(". So two cells that read each other through the same transposition have hidden "
                        + "symmetries, but no uniform one. Every closed walk between them passes the "
                        + "transposition an even number of times."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Theorem);

    private static DocumentBlock Definition(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Definition);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(params Formula[] items) => Seq(Amp, Seq(items));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) =>
        "cell-network-hidden-rotations-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula BalancedFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("V"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("N"), Eq, Open, F.Id("G"),
            Comma, Sp, F.Id("s"), Close, Sp, Colon, Sp, Op("Net"), Underscore, Grp(D(3)), Open, F.Id("V"), Close,
            Close, Comma, SemiSpace, Op("Balanced"), Open, F.Id("N"), Close, Sp, Leftrightarrow),
        Row(
            Quad, Sp, Forall, Sp, Open, F.Id("i"), Sp, Colon, Sp, F.Id("V"), Close, Open, F.Id("w"), Sp, Colon, Sp,
            Op("Walk"), Underscore, Grp(F.Id("G")), Open, F.Id("i"), Comma, Sp, F.Id("i"), Close, Close, Comma,
            SemiSpace, D(2), Sp, Mid, Sp, Op("card"), OpenBrace, Open, F.Id("j"), Comma, Sp, F.Id("k"), Close, Sp,
            InMacro, Sp, F.Id("w"), Sp, Mid, Sp, Op("sgn"), Open, F.Id("s"), Underscore, Grp(F.Id("jk")), Close, Eq,
            Minus, D(1), CloseBrace));

    private static Formula HiddenSymmetriesFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("V"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("N"), Sp, Colon, Sp, Op("Net"),
            Underscore, Grp(D(3)), Open, F.Id("V"), Close, Close, Comma, SemiSpace, Op("Hid"), Open, F.Id("N"), Close,
            Eq, OpenBrace, Open, Pi, Comma, Sp, Tau, Close, Sp, InMacro, Sp, Op("Sym"), Open, F.Id("N"), Close, Sp,
            Mid, Sp, Pi, Eq, D(1), CloseBrace));

    private static Formula StaggeredFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("V"), Sp, Colon, Sp, Op("Type"), Close, Open, Theta, Sp, Colon, Sp, F.Id("V"), Sp,
            To, Sp, OpenBrace, D(1), Comma, Sp, Minus, D(1), CloseBrace, Close, Open, F.Id("a"), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("Z")), Slash, D(3), Close, Comma, SemiSpace, Op("st"), Underscore, Grp(Theta), Open,
            F.Id("a"), Close, Eq, Open, D(1), Comma, Sp, F.Id("i"), Sp, Mapsto, Sp, Rho, Underscore, Grp(Theta,
            Underscore, Grp(F.Id("i")), F.Id("a")), Close));

    private static Formula BalancedIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("V"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("N"), Eq, Open, F.Id("G"),
            Comma, Sp, F.Id("s"), Close, Sp, Colon, Sp, Op("Net"), Underscore, Grp(D(3)), Open, F.Id("V"), Close,
            Close, Comma, SemiSpace, Op("Balanced"), Open, F.Id("N"), Close, Sp, Leftrightarrow),
        Row(
            Quad, Sp, Exists, Sp, Open, Theta, Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, OpenBrace, D(1), Comma, Sp,
            Minus, D(1), CloseBrace, Close, Comma, SemiSpace, Forall, Sp, Open, F.Id("i"), Comma, Sp, F.Id("j"), Sp,
            Colon, Sp, F.Id("V"), Close, Comma, SemiSpace, F.Id("i"), Sp, Sim, Sp, F.Id("j"), Sp, Rightarrow, Sp,
            Theta, Underscore, Grp(F.Id("i")), Theta, Underscore, Grp(F.Id("j")), Eq, Op("sgn"), Open, F.Id("s"),
            Underscore, Grp(F.Id("ij")), Close));

    private static Formula ExistsHiddenSymmetryIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("V"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("N"), Eq, Open, F.Id("G"),
            Comma, Sp, F.Id("s"), Close, Sp, Colon, Sp, Op("Net"), Underscore, Grp(D(3)), Open, F.Id("V"), Close,
            Close, Comma, SemiSpace, Op("Connected"), Open, F.Id("G"), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Open, Open, Exists, Sp, F.Id("g"), Eq, Open, Pi, Comma, Sp, Tau, Close, Sp, InMacro, Sp,
            Op("Sym"), Open, F.Id("N"), Close, Comma, SemiSpace, Pi, Eq, D(1), Sp, Land, Sp, F.Id("g"), Sp, Neq, Sp,
            D(1), Close, Sp, Leftrightarrow, Sp, Op("Balanced"), Open, F.Id("N"), Close, Close),
        Row(
            Quad, Sp, Land, Sp, Forall, Sp, Open, Theta, Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, OpenBrace, D(1), Comma,
            Sp, Minus, D(1), CloseBrace, Close, Comma, SemiSpace, Open, Forall, Sp, Open, F.Id("i"), Comma, Sp,
            F.Id("j"), Sp, Colon, Sp, F.Id("V"), Close, Comma, SemiSpace, F.Id("i"), Sp, Sim, Sp, F.Id("j"), Sp,
            Rightarrow, Sp, Theta, Underscore, Grp(F.Id("i")), Theta, Underscore, Grp(F.Id("j")), Eq, Op("sgn"), Open,
            F.Id("s"), Underscore, Grp(F.Id("ij")), Close, Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Quad, Sp, Exists, Sp, Open, F.Id("e"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Slash, D(3), Sp,
            To, Sp, Op("Hid"), Open, F.Id("N"), Close, Close, Comma, SemiSpace, Op("GroupIsomorphism"), Open,
            F.Id("e"), Close, Sp, Land, Sp, Forall, Sp, Open, F.Id("a"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Slash,
            D(3), Close, Comma, SemiSpace, F.Id("e"), Open, F.Id("a"), Close, Eq, Op("st"), Underscore, Grp(Theta),
            Open, F.Id("a"), Close));

    private static Formula UniformRotationMemSymmetriesIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("V"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("N"), Eq, Open, F.Id("G"),
            Comma, Sp, F.Id("s"), Close, Sp, Colon, Sp, Op("Net"), Underscore, Grp(D(3)), Open, F.Id("V"), Close,
            Close, Open, F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Slash, D(3), Close, Comma, SemiSpace,
            F.Id("b"), Sp, Neq, Sp, D(0), Sp, Rightarrow),
        Row(
            Quad, Sp, Open, Open, D(1), Comma, Sp, F.Id("i"), Sp, Mapsto, Sp, Rho, Underscore, Grp(F.Id("b")), Close,
            Sp, InMacro, Sp, Op("Sym"), Open, F.Id("N"), Close, Sp, Leftrightarrow, Sp, Forall, Sp, Open, F.Id("i"),
            Comma, Sp, F.Id("j"), Sp, Colon, Sp, F.Id("V"), Close, Comma, SemiSpace, F.Id("i"), Sp, Sim, Sp,
            F.Id("j"), Sp, Rightarrow, Sp, Op("sgn"), Open, F.Id("s"), Underscore, Grp(F.Id("ij")), Close, Eq, D(1),
            Close));
}
