using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Forbidden;

internal sealed class NyldonPrefixDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/Forbidden/NyldonPrefix.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Rewriting/charlier2019nyldon");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The binary prefix 1000100101 is forbidden but outside the family in CPS Proposition 9.",
        H("A forbidden Nyldon prefix outside Proposition 9"),
        Blocks(
            Paragraph(Text("Open Problem 11 (p. 6) asks for the forbidden-prefix language. "
                + "Its second sentence asks whether any forbidden prefix lies outside the family F "
                + "of Proposition 9 (p. 5). The alphabet here is the ordered two-element alphabet 0 < 1.")),
            Node("word", "Word", "Binary words",
                "A word is a finite list of letters from Fin 2, with ordinary lexicographic "
                + "order including the proper-prefix convention.", DescribeRole.Definition),
            Node("lex-less", "lexLess", "Lexicographic comparison",
                "Compare first differing letters, or put the shorter word first when it is a "
                + "proper prefix.", DescribeRole.Definition),
            Node("push", "push", "Insertion and merging",
                "Prepend a word to the suffix factors, merging it with the first factor as "
                + "long as the inserted word is lexicographically greater.", DescribeRole.Definition),
            Node("nf", "nf", "Right-to-left factorization",
                "Scan from right to left, inserting one letter at a time. The empty word has "
                + "the empty factor list. Algorithm 1 and Proposition 18 (p. 10) describe "
                + "the scan for nonempty input.", DescribeRole.Definition,
                provenance: AssessedProvenance.FromRepo(Source)),
            Node("nyldon", "Nyldon", "Recursive Nyldon membership",
                "A word is nonempty and has no nondecreasing factorization wholly into shorter "
                + "Nyldon words. Recursion decreases word length, so letters satisfy the "
                + "definition and the empty word is excluded (Definition 4, p. 4).",
                DescribeRole.Definition, provenance: AssessedProvenance.FromLiterature(Source)),
            Node("factorization", "Factorization", "Nyldon factorization",
                "The factors concatenate to the word, are pairwise nondecreasing in lexicographic "
                + "order, and each belongs to Nyldon.", DescribeRole.Definition),
            Node("forbidden-prefix", "ForbiddenPrefix", "Forbidden prefixes",
                "For every finite binary extension u, the concatenation p u fails Nyldon "
                + "membership (Definition 8, p. 5).", DescribeRole.Definition,
                provenance: AssessedProvenance.FromLiterature(Source)),
            Node("family-f", "FamilyF", "The family F of Proposition 9",
                "There is a decomposition p = p1 p2 p3 with p1 Nyldon and p1 at most p2 "
                + "in lexicographic order. For every u and every Nyldon factorization "
                + "n :: ns of p2 p3 u, the length of n is at least the length of p2.",
                DescribeRole.Definition, provenance: AssessedProvenance.FromLiterature(Source)),
            Node("forbidden-prefix-existence", "result", "The explicit witness",
                "The word 1000100101 is a forbidden prefix and does not belong to F. "
                + "The algorithm bridge proves that every computed factor is nonempty and "
                + "recomputes to a singleton. A lexicographic upper bound on its output "
                + "propagates backwards through every merge. This gives a concatenation law "
                + "for ordered singleton factors. Word-length induction then establishes "
                + "equivalence with recursive Nyldon membership, followed by existence and "
                + "uniqueness of the nondecreasing factorization. "
                + "For an arbitrary finite extension, the computed first factor is either "
                + "1000 or 1000100, of lengths four and seven. Both are shorter than the "
                + "ten-letter prefix, which excludes Nyldon membership by the bridge. "
                + "Every element of F has a fixed first Nyldon factor over all extensions, "
                + "because p2 is a prefix of the first suffix factor and p1 can be "
                + "prepended in nondecreasing order. The empty extension gives "
                + "(1000100,101), whereas extension by 0 gives (1000,1001010). "
                + "The first factors differ, excluding membership in F. The result "
                + "answers the existence question in the second sentence of Open Problem 11. "
                + "The characterization of the entire forbidden-prefix language remains open here.",
                DescribeRole.Theorem, StatementSource.FromAuthor(ResultFormula()),
                AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("charlier-et-al-2019-nyldon-forbidden-prefix"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Node(string id, string declaration, string title,
        string prose, DescribeRole role, StatementSource? statement = null,
        AssessedProvenance? provenance = null, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), statement ?? StatementSource.WithoutFormula(),
            provenance ?? AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula ResultFormula()
    {
        var p = F.Id("p");
        var bits = Seq(OpenBracket, D(1), Comma, D(0), Comma, D(0), Comma, D(0), Comma,
            D(1), Comma, D(0), Comma, D(0), Comma, D(1), Comma, D(0), Comma, D(1), CloseBracket);
        return Disp(new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("p"),
            Seq(Operatorname, Grp(F.Id("Word"))), Seq(
                Equal(p, bits), Sp, Land, Sp,
                Call("ForbiddenPrefix", p), Sp, Land, Sp, Neg, Sp, Call("FamilyF", p))));
    }
}
