using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Price;

internal sealed class HyperDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exponent of a unit tensor; hyperedges are convex", H("The exponent of a unit tensor; hyperedges are convex"),
        Blocks(
            Paragraph(Text("For a spectral point F over the parties I and a map π : A → I, the number `hexp F π` is the exponent g of the unit tensor with one leg at π a for every a in A (a hyperedge): F has the value n ^ g at the one of size n. This file has the simple facts on g (it depends only on the set of parties, it is a distance for two parties, legs can be moved along edges), and the lemma \"hyperedges are convex\": if every leg is moved to the midpoint of two places, g is at most the mean of the two values.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Price/Hyper.hexp_pull"),
                H("hexp_pull"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The exponents of unit tensors for a pull-back of a spectral point.")))))));
}
