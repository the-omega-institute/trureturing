using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.AtlasThickness;

internal sealed class WordOrderDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/AtlasThickness/WordOrder";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Three finite ranks realize the lexicographic powers of the standard example.",
            "symbolic-word-order-proof",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Data.Fintype.Prod"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Logic.Equiv.Fin.Basic")),
        H("Lexicographic powers of the six-letter standard example"),
        Blocks(
            Node("word", "Word", "Words on the standard example", DescribeRole.Definition,
                "A letter has an index in Fin 3 and a Boolean that is false for a lower letter and true for an upper letter. "
                + "Length zero has the single empty word. At each positive length a word consists of a letter and a shorter word."),
            Node("word-order", "wordLE", "First differing letter", DescribeRole.Definition,
                "Equal words are comparable. At the first differing position, the smaller letter must be lower, "
                + "the larger letter must be upper, and their indices must differ. The partial order instance uses this relation."),
            Node("rank-realizer", "HasRealizer", "Finite rank realizers", DescribeRole.Definition,
                "A realizer of size d is a family indexed by Fin d of injective natural-number ranks on the words. "
                + "One word is below another exactly when its rank is at most the other's in every entry. "
                + "An injective rank pulls back a total order, and enumerating a finite linear extension gives such a rank. "
                + "The entries may repeat."),
            Node("three-realizer", "three_realizer", "Three ranks realize every word length", DescribeRole.Theorem,
                "For index i, the two other lower letters come first, followed by the upper letter at i, the lower letter at i, "
                + "and the two other upper letters. Each pair of other letters is ordered cyclically starting at i plus one modulo three. "
                + "The intersection of the three strict letter orders consists exactly of the lower-to-upper comparisons with distinct indices. "
                + "For each order, the letter ranks are the base-six digits of the word rank, with the first letter most significant. "
                + "The three word ranks therefore compare at the same first differing position. At length zero each rank is zero."))));

    private static DocumentBlock Node(string id, string name, string heading, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
