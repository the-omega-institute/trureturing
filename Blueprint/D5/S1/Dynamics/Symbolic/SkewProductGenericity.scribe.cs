using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic;

internal sealed class SkewProductGenericityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S1/Dynamics/Symbolic/SkewProductGenericity.";
    private static readonly LibraryNoteRef SymbolicDynamics =
        LibraryNoteRef.Create("D5/L/ConceptDynamics/lindmarcus2021symbolic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Among all letter sequences, those that carry the least possible number of orbits form a dense "
        + "G-delta set and have full probability for independent letters.",
        H("How many orbits a typical letter sequence carries"),
        Blocks(
            Paragraph(
                Text("Let "),
                M(F.Id("A")),
                Text(" be a finite set of states and let each letter "),
                M(F.Id("c")),
                Text(" of a set "),
                M(F.Id("B")),
                Text(" act on it by a map "),
                M(F.Id("g"), Underscore, Grp(F.Id("c")), Sp, Colon, Sp, F.Id("A"), Sp, To, Sp, F.Id("A")),
                Text(". An orbit over a bi-infinite letter sequence "),
                M(F.Id("b")),
                Text(" is a sequence "),
                M(F.Id("y"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp, F.Id("A")),
                Text(" with "),
                M(
                    F.Id("y"), Underscore, Grp(F.Id("k"), Plus, D(1)), Eq, F.Id("g"), Underscore, Grp(F.Id("b"),
                    Underscore, Grp(F.Id("k"))), Open, F.Id("y"), Underscore, Grp(F.Id("k")), Close),
                Text(" for all "),
                M(F.Id("k")),
                Text(", and "),
                M(Op("Orb"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Close),
                Text(" is the set of these orbits. For a word "),
                M(F.Id("u")),
                Text(" let "),
                M(F.Id("g"), Underscore, Grp(F.Id("u"))),
                Text(" be the composite of its maps, and let "),
                M(Op("r"), Open, F.Id("g"), Close),
                Text(" be the least number of values of any such composite. Every letter sequence carries at "
                    + "least "),
                M(Op("r"), Open, F.Id("g"), Close),
                Text(" and at most "),
                M(Lvert, Sp, F.Id("A"), Sp, Rvert),
                Text(" orbits.")),
            Paragraph(
                Text("This page shows that the least number is the typical one, both in the sense of "
                    + "topology and in the sense of probability.")),
            Theorem("skew-product-genericity-is-g-delta-and-dense-minimal-orbits", "isGδ_and_dense_minimal_orbits", "The least number is topologically generic",
                IsGDeltaAndDenseMinimalOrbitsFormula(), AssessedProvenance.FromRepo(SymbolicDynamics),
                Paragraph(
                    Text("The letters carry the discrete topology and the sequences the product topology, so "
                        + "two sequences are close if they agree on a long interval around zero. A G-delta "
                        + "set is a countable intersection of open sets, written "),
                    M(Op("IsGdelta")),
                    Text(". The sequences with the largest possible number of orbits are also dense exactly "
                        + "if some letter acts as a bijection. For this last clause there must be a letter at "
                        + "all, because the empty set is dense in an empty space.")),
                Paragraph(
                    Text("A sequence carries "),
                    M(Op("r"), Open, F.Id("g"), Close),
                    Text(" orbits exactly when words with "),
                    M(Op("r"), Open, F.Id("g"), Close),
                    Text(" values occur below every position. For each position this is an open condition. "
                        + "It is dense because such a word can be inserted far in the past without changing a "
                        + "given finite window. For the last clause one replaces the far past by the "
                        + "bijective letter. Conversely, a sequence with "),
                    M(Lvert, Sp, F.Id("A"), Sp, Rvert),
                    Text(" orbits has only bijective letters below some position."))),
            Theorem("skew-product-genericity-ae-ncard-orbits-eq-min-rank", "ae_ncard_orbits_eq_minRank", "The least number is almost sure",
                AeNcardOrbitsEqMinRankFormula(), AssessedProvenance.FromRepo(SymbolicDynamics),
                Paragraph(
                    Text("The letters are chosen independently with the common law "),
                    M(Nu),
                    Text(", and "),
                    M(Nu, Caret, Grp(Mathbb, Grp(F.Id("Z")))),
                    Text(" is the product measure. Some word with "),
                    M(Op("r"), Open, F.Id("g"), Close),
                    Text(" values must use only letters of positive probability. This holds in particular if "
                        + "every letter has positive probability, as for the uniform law on a finite set. "
                        + "Some such condition is needed: if one letter has probability one and acts as the "
                        + "identity, almost every sequence carries "),
                    M(Lvert, Sp, F.Id("A"), Sp, Rvert),
                    Text(" orbits, whatever the other letters do.")),
                Paragraph(
                    Text("Such a word has positive probability at any given place. By the second Borel-Cantelli "
                        + "lemma, applied to disjoint places, it occurs infinitely often in the past with "
                        + "probability one."))))));

    private static DocumentBlock Theorem(
        string id, string name, string title, Formula formula, AssessedProvenance provenance,
        params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Theorem);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(params Formula[] items) => Seq(Amp, Seq(items));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula IsGDeltaAndDenseMinimalOrbitsFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("B"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("Finite"), Open, F.Id("A"), Close, CloseBracket, OpenBracket, Op("Topology"), Open, F.Id("B"), Close,
            CloseBracket, OpenBracket, Op("Discrete"), Open, F.Id("B"), Close, CloseBracket, Open, F.Id("g"), Sp,
            Colon, Sp, F.Id("B"), Sp, To, Sp, F.Id("A"), Sp, To, Sp, F.Id("A"), Close, Comma),
        Row(
            Quad, Sp, Op("IsGdelta"), Open, OpenBrace, F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp,
            F.Id("B"), Sp, Mid, Sp, Lvert, Sp, Op("Orb"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Close, Sp,
            Rvert, Eq, Op("r"), Open, F.Id("g"), Close, CloseBrace, Close),
        Row(
            Quad, Sp, Land, Sp, Op("Dense"), Open, OpenBrace, F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp,
            To, Sp, F.Id("B"), Sp, Mid, Sp, Lvert, Sp, Op("Orb"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Close,
            Sp, Rvert, Eq, Op("r"), Open, F.Id("g"), Close, CloseBrace, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Op("Nonempty"), Open, F.Id("B"), Close, Sp, Rightarrow, Sp, Open, Op("Dense"),
            Open, OpenBrace, F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp, F.Id("B"), Sp, Mid, Sp,
            Lvert, Sp, Op("Orb"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Close, Sp, Rvert, Eq, Lvert, Sp,
            F.Id("A"), Sp, Rvert, CloseBrace, Close, Sp, Leftrightarrow, Sp, Exists, Sp, Open, F.Id("c"), Sp, Colon,
            Sp, F.Id("B"), Close, Comma, SemiSpace, Op("Bijective"), Open, F.Id("g"), Underscore, Grp(F.Id("c")),
            Close, Close, Close));

    private static Formula AeNcardOrbitsEqMinRankFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("B"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("Finite"), Open, F.Id("A"), Close, CloseBracket, OpenBracket, Op("MeasurableSpace"), Open, F.Id("B"),
            Close, CloseBracket, OpenBracket, Op("MeasurableSingletons"), Open, F.Id("B"), Close, CloseBracket, Open,
            F.Id("g"), Sp, Colon, Sp, F.Id("B"), Sp, To, Sp, F.Id("A"), Sp, To, Sp, F.Id("A"), Close),
        Row(
            Quad, Sp, Open, Nu, Sp, Colon, Sp, Op("Measure"), Open, F.Id("B"), Close, Close, OpenBracket,
            Op("Probability"), Open, Nu, Close, CloseBracket, Comma),
        Row(
            Quad, Sp, Open, Exists, Sp, Open, F.Id("u"), Sp, Colon, Sp, Op("List"), Open, F.Id("B"), Close, Close,
            Comma, SemiSpace, Lvert, Sp, F.Id("g"), Underscore, Grp(F.Id("u")), Open, F.Id("A"), Close, Sp, Rvert, Eq,
            Op("r"), Open, F.Id("g"), Close, Sp, Land, Sp, Forall, Sp, Open, F.Id("c"), Sp, InMacro, Sp, F.Id("u"),
            Close, Comma, SemiSpace, Nu, Open, OpenBrace, F.Id("c"), CloseBrace, Close, Sp, Neq, Sp, D(0), Close, Sp,
            Rightarrow),
        Row(
            Quad, Sp, Nu, Caret, Grp(Mathbb, Grp(F.Id("Z"))), Open, OpenBrace, F.Id("b"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Sp, To, Sp, F.Id("B"), Sp, Mid, Sp, Lvert, Sp, Op("Orb"), Underscore, Grp(F.Id("g")),
            Open, F.Id("b"), Close, Sp, Rvert, Sp, Neq, Sp, Op("r"), Open, F.Id("g"), Close, CloseBrace, Close, Eq,
            D(0)));
}
