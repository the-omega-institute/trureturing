using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset;

internal sealed class BergmanQuestion44RefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Poset/BergmanQuestion44Refutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/bergman2026posetproducts");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A connected finite counterexample to Bergman's Question 4.4 on products of posets.",
        H("Bergman's Question 4.4 is false"),
        Blocks(
            Describe.Lean(DescribeId.Create("bergman44-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The universal equality assertion"),
                StatementSource.FromAuthor(Disp(F.Id("claim"))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The claim quantifies over nonempty partial orders, "
                    + "connectedness, exact chain-product dimension, and exact absorbency. "
                    + "It includes both prerequisites from equation (4.5) and asserts "
                    + "the upper-bound equality for the product."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("bergman44-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A connected counterexample"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take P to be the standard example S3 times the two-element chain. "
                        + "Take Q to be the three-element V-poset with one minimum and two "
                        + "incomparable covers. Both comparability graphs are connected.")),
                    Paragraph(Text(
                        "The explicit chain embeddings and standard-example lower bounds give "
                        + "dim(P) = 3, dim(Q) = 2, and dim(P times Q) = 3. The arbitrary-chain "
                        + "embeddings and two-chain obstructions give abs(P) = abs(Q) = 1. "
                        + "The prerequisites are 1 <= 2 and 1 <= 3, while the upper expression "
                        + "in (4.5) is 4. Thus the claimed equality fails.")),
                    Paragraph(Text(
                        "The same values hold when the two-element factor is replaced by any small "
                        + "linear order C containing a strictly ordered pair. A fixed chain point "
                        + "gives the S3 dimension lower bound and links the fibers for connectivity. "
                        + "The ordered pair embeds the two-element chain, so the same two-chain "
                        + "obstruction still gives abs(S3 times C) = 1. The product with V still "
                        + "has exactly three coordinates in the chain-product dimension. "
                        + "For a singleton chain C, S3 times C is order-isomorphic to S3 and has "
                        + "absorbency 2 by Bergman's (4.2), so both prerequisites still hold and "
                        + "the upper bound in (4.5) equals the product dimension, "
                        + "3 + 2 - max(2, 1) = 3."))),
                DescribeRole.Theorem))));
}
