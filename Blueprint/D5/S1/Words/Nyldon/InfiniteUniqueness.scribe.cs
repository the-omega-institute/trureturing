using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Nyldon;

internal sealed class InfiniteUniquenessDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/Nyldon/InfiniteUniqueness.";
    private static readonly LibraryNoteRef FleischmannHuchNowotka =
        LibraryNoteRef.Create("D5/L/Automata/fleischmannhuchnowotka2023infinitenyldon");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniqueness of an infinite sequence of finite Nyldon factors.",
        H("Infinite Nyldon Factorization"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("infinite-nyldon-uniqueness"),
                DeclarationHandle.Create(Prefix + "typeOne_unique"),
                H("At most one type-(1) factorization exists"),
                StatementSource.FromAuthor(Disp(Implies(
                    new Formula.Logic(
                        Call("TypeOne", "w", "base", "f"),
                        FormulaLogicOperator.And,
                        Call("TypeOne", "w", "base", "g")),
                    new Formula.Relation(F.Id("f"), FormulaRelationOperator.Equal, F.Id("g"))))),
                AssessedProvenance.FromLiterature(FleischmannHuchNowotka),
                Blocks(Paragraph(Text(
                    "The alphabet is any finite totally ordered type. TypeOne requires finite nonempty "
                    + "Nyldon factors, adjacent lexicographic nondecrease, and equality of every finite "
                    + "concatenation with the corresponding prefix of the suffix starting at base. "
                    + "The positive factor lengths ensure these prefixes cover that suffix. "
                    + "This is the uniqueness part of the second form (class II) in "
                    + "Fleischmann, Huch and Nowotka, Theorem 3.1 (p. 27). Their theorem also covers "
                    + "the form with an infinite final factor. "
                    + "The shorter of two unequal heads is deleted from both factorizations. "
                    + "The residual of the longer head is refactored by finite Nyldon existence, "
                    + "and the proper Nyldon suffix inequality preserves sortedness. "
                    + "A complete deletion weakly increases its own head, while a partial deletion "
                    + "strictly decreases the opposing head. Each residual remains inside its original "
                    + "factor. The common offset advances and must reach every subsequent original "
                    + "boundary. At the boundaries of the stream with the initially smaller head, "
                    + "all later selected heads have length strictly below that initial length. "
                    + "There are only finitely many such words, contradicting strict descent. "
                    + "The finite Nyldon definition, finite existence, indecomposability, and the "
                    + "proper-suffix inequality follow from the recursive definition. "
                    + "See Charlier, Philibert and Stipulanti, Definition 4, Proposition 5 "
                    + "and Theorem 13 (arXiv:1804.09735v2)."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Kishi et al. (arXiv:2507.23659v2), Definition 1, give the first factors a, b, ba and baabbaa. "
                + "For one-based n ≥ 5 the factor is b followed by TM_(2n−8), the letterwise "
                + "complement of TM_(2n−6), and the letterwise complement of TM_(2n−6) with its "
                + "last letter deleted. Here TM_k is the length-2^k prefix of the Thue–Morse word. "
                + "Their Theorem 3 supplies prefix coverage, lexicographic nondecrease and Nyldon "
                + "membership. With a < b and offset zero, these properties give TypeOne for "
                + "the displayed sequence, so every type-(1) factorization equals that sequence.")))));

    private static Formula Call(string name, params string[] args) =>
        new Formula.Apply(F.Id(name), [.. args.Select(F.Id)]);

    private static Formula Implies(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);
}
