using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Cartesian;

internal sealed class TernarySquareFreeCodeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/Cartesian/TernarySquareFreeCode.";
    private const string ShibataBibKey = "shibatamienokopplinenaga2026squarefreeness";
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Letter = Call("Fin", D(3));
    private static readonly Formula Word = F.Id("Word");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A width-six ternary code avoiding Cartesian-tree squares of half-length at least three.",
        H("Ternary Cartesian-tree square avoidance"),
        Blocks(
            Paragraph(Text("The letters are 0, 1 and 2 in increasing order, and Word is the type of "
                + "sequences of these letters indexed by the natural numbers. The tree "
                + "CT(x,i,h) of the half-open interval [i,i+h) is empty when h is zero. Otherwise "
                + "its root is the leftmost occurrence of the minimum letter. Its left and right "
                + "subtrees come from the positions before and after that root, in that order.")),
            Result("code-injective", "code_injective", "The three distinct codewords",
                All("a", Letter, All("b", Letter, Imp(Equal(Call("code", F.Id("a")),
                    Call("code", F.Id("b"))), Equal(F.Id("a"), F.Id("b"))))),
                Blocks(Paragraph(Text("For each source letter, code is a function from the "
                    + "six offsets 0 through 5 to the ternary alphabet. In source order 0, 1, 2, "
                    + "the codewords are 000101, 000221 and 022211. The pairs of letters at "
                    + "offsets one and three are (0,1), (0,2) and (2,2), so the code is injective.")))),
            Result("universal-width-six", "universal_width_six", "Every square-free ternary source",
                All("s", Word, Imp(Call("Squarefree", F.Id("s")), Avoidance(Call("encode", F.Id("s"))))),
                Blocks(
                    Paragraph(Text("The encoded letter at index i is the letter at offset i mod 6 "
                        + "of the codeword for source index floor(i/6). A source is square-free "
                        + "when each pair of adjacent nonempty factors of equal length differs "
                        + "at some offset.")),
                    Paragraph(Text("The fingerprint of a window of length n has one bit for "
                        + "each pair of offsets 0 ≤ u < v < n, ordered by v and then by u. "
                        + "The bit is true exactly when the letter at v is strictly smaller than "
                        + "every letter at offsets u through v−1. Then v is the leftmost minimum "
                        + "of the closed subinterval from u to v. To read the bit from the tree, "
                        + "recurse if the interval lies entirely on one side of the root. If it "
                        + "contains the root, the bit is true exactly when v is the root. "
                        + "Equal half-trees therefore give equal fingerprints on all corresponding "
                        + "subwindows that fit inside the halves.")),
                    Paragraph(Text("For half-length h equal to 3 or 4, write the start phase as "
                        + "p and take three consecutive source letters a, b, c starting at "
                        + "source index floor(i/6). The halves lie in "
                        + "the concatenation of their codewords because p + 2h ≤ 13. "
                        + "The check short_exclusion compares the length-h fingerprints at "
                        + "offsets p and p + h for every phase and all triples with a ≠ b, "
                        + "with c arbitrary. It finds no equal pair among the 108 comparisons "
                        + "at each half-length. The sets of possible fingerprints on the two sides "
                        + "are disjoint for each phase and half-length except when h = 4 and p = 4. "
                        + "In that case, each shared fingerprint forces a = b. Square-freeness "
                        + "at half-length one supplies a ≠ b.")),
                    Paragraph(Text("For h ≥ 5, compare the first five letters of the halves. "
                        + "The check phase_of_signature uses all nine ordered pairs of source "
                        + "letters at each of the six phases. Equal five-letter fingerprints "
                        + "force equal phases even if either source pair has repeated letters. "
                        + "Thus h = 6k for some k ≥ 1. At a fixed phase, letter_of_signature "
                        + "uses the same pair domain and shows that equal six-letter fingerprints "
                        + "force equal first source letters at phases 0 through 4 and equal "
                        + "second source letters at phase 5. The six-letter windows at offsets "
                        + "6j for 0 ≤ j < k lie entirely within the halves. Their agreements "
                        + "give a source square of half-length k starting at floor(i/6), "
                        + "or at floor(i/6) + 1 in phase 5.")))),
            Result("shibata-ternary-witness", "shibata_ternary_witness", "An infinite ternary word",
                new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("x"), Word,
                    Avoidance(F.Id("x"))),
                Blocks(Paragraph(Text("Let t be the zero-indexed Thue–Morse word with bits "
                    + "viewed as integers. The source letter at n is one plus t(n+1) minus t(n). "
                    + "A square of length twice h in this source would force the difference "
                    + "t(i+h+j) minus t(i+j) to be constant for j from zero through h. Twice "
                    + "that integer constant is t(i+2h) minus t(i), so it vanishes. This gives "
                    + "an overlap in Thue–Morse. An odd overlap period forces alternation and "
                    + "contradicts repetition at the period shift. An even overlap period "
                    + "descends to half that period on one parity class. The encoding supplies "
                    + "an infinite word for the Cartesian-tree equivalence cell at alphabet "
                    + "size three and half-length threshold three in Tables 1 and 2 of "
                    + "Relaxation of Square-Freeness."))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Automata/" + ShibataBibKey))))));

    private static Formula Avoidance(Formula word)
    {
        Formula i = F.Id("i"), h = F.Id("h");
        Formula next = new Formula.Binary(i, FormulaBinaryOperator.Add, h);
        return All("i", Nat, All("h", Nat, Imp(
            new Formula.Relation(D(3), FormulaRelationOperator.LessThanOrEqual, h),
            NotEqual(Call("CT", word, i, h), Call("CT", word, next, h)))));
    }

    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(F.Id(name), [.. args]);

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);

    private static Formula Imp(Formula antecedent, Formula consequent) =>
        new Formula.Logic(antecedent, FormulaLogicOperator.Implies, consequent);

    private static DocumentBlock Result(string id, string name, string title, Formula formula,
        BlockSequence proof, AssessedProvenance? provenance = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(F.Disp(formula)), provenance ?? AssessedProvenance.FromRepo(),
            proof, DescribeRole.Theorem);
}
