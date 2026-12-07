using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Algebra;

internal sealed class ReesPartialInnerDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S0/Certificates/Algebra/ReesPartialInner.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/araujo2026partialinner");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The literal partial inner maps of a Rees matrix semigroup have Brandt coordinates.",
        H("Partial inner maps in Brandt coordinates"),
        Blocks(
            Node("rees", "Rees matrix multiplication", "Rees", DescribeRole.Definition,
                "The carrier consists of triples (i,a,lambda). The product with (j,b,mu) has "
                + "row i, column mu, and entry a times P(lambda,j) times b. The row and column "
                + "types and the group are arbitrary, and every sandwich entry is group-valued."),
            Node("rees-product", "Associative Rees product", "reesSemigroup", DescribeRole.Definition,
                "Associativity follows by expanding the two sandwich entries and using "
                + "associativity in the coefficient group."),
            Node("partial-maps", "Partial bijections", "PartialMaps", DescribeRole.Definition,
                "The underlying partial equivalence records an option-valued map and its inverse."),
            Node("partial-map-monoid", "Composition in application order", "partialMapsMonoid",
                DescribeRole.Definition, "Multiply maps by applying the left factor first. "
                + "The unit is the total identity map."),
            Node("domain", "Domain of a partial conjugation", "Domain", DescribeRole.Definition,
                "The two domain equations are uvx=x and xuv=x inside the identity extension."),
            Node("generator", "The partial conjugating bijection", "generator", DescribeRole.Definition,
                "The output on the domain is vxu. Swapping u and v gives the inverse partial "
                + "bijection. The option-valued map returns none off the domain."),
            Node("conjugators", "The identity convention", "IsConjugator", DescribeRole.Definition,
                "A conjugator is an original Rees element, or the formal added identity "
                + "when the block index type is nontrivial."),
            Node("inn", "Literal generated monoid", "Inn", DescribeRole.Definition,
                "Use multiplicative closure with total identity. The generating pairs use the "
                + "original semigroup elements together with the added identity exactly when "
                + "there is more than one block. Inversion preserves the closure."),
            Node("labels", "The central quotient", "CentralQuotient", DescribeRole.Definition,
                "The group of labels is G modulo its center, the kernel of the conjugation map."),
            Node("brandt", "Brandt multiplication", "Brandt", DescribeRole.Definition,
                "An arrow carries a source block, a label, and a target block. Products with "
                + "matching middle blocks multiply the labels in application order. Mismatches "
                + "give the absorbing zero. The global identity is a separate constructor "
                + "when there is more than one block. In one block the identity is the loop "
                + "with identity label."),
            Node("brandt-unit", "The Brandt identity", "unit", DescribeRole.Definition,
                "On multiple blocks use the global unit. On a single block use its identity loop."),
            Node("brandt-product", "The Brandt product", "product", DescribeRole.Definition,
                "Concatenate matching arrows and multiply their group labels. An unmatched "
                + "pair gives zero, which absorbs on both sides."),
            Node("brandt-monoid", "The Brandt monoid with zero", "brandtMonoidWithZero",
                DescribeRole.Definition, "The Brandt product is associative and the stated "
                + "unit and absorbing zero give a monoid with zero."),
            Node("identification", "The multiplicative equivalence", "brandtEquiv", DescribeRole.Definition,
                "For nonempty index types and a nonsingleton Rees carrier, the displayed "
                + "equivalence maps zero to the empty map and the separate global unit to "
                + "the total identity. At block (i,lambda) use the coordinate P(lambda,i)a. "
                + "An arrow labelled by c modulo the center acts in these coordinates by "
                + "t -> c inverse times t times c. All local arrows occur. Partial-map "
                + "composition agrees with the Brandt product, so the sandwich matrix disappears."),
            Node("inverse", "Inversion in the generated monoid", "innInvolutiveInv",
                DescribeRole.Definition, "Inversion takes the inverse partial bijection. "
                + "It swaps the inputs of a generator and reverses the order of a product."),
            Node("singleton", "A carrier with at most one element", "inn_subsingleton", DescribeRole.Theorem,
                "When the Rees carrier has at most one element, every allowed generator "
                + "equals the identity and the generated monoid has one element."))));

    private static DocumentBlock Node(string id, string title, string name, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
