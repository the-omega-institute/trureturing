using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.NormalSubgroupOrders;

internal sealed class SimpleProductDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/FiniteGroups/das2026propertyd");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Subset products of the factor orders characterize property D for finite products of nonabelian simple groups.",
        H("Das Problem 7.3 for Direct Products"),
        Blocks(
            Result("coordinateSubproduct_normal", "coordinate-subproduct-normal", "Normality of coordinate subproducts",
                "A coordinate subproduct consists of tuples that are the identity at every unselected coordinate. Conjugation preserves these identities."),
            Result("coordinateSubproduct_injective", "coordinate-subproduct-injective", "Recovery of the indices",
                "Each nontrivial factor has an element other than the identity. Inserting that element at its coordinate tests whether the coordinate belongs to the selected subset."),
            Result("card_coordinateSubproduct", "card-coordinate-subproduct", "Order of a coordinate subproduct",
                "Restriction to the selected indices gives a bijection to the product of the corresponding factors. Extending a tuple by the identity in all other coordinates is the inverse."),
            Result("existsUnique_coordinateSubproduct", "exists-unique-coordinate-subproduct", "Classification of normal subgroups",
                "For an element of a normal subgroup with a nonidentity coordinate, the trivial center of the factor gives a noncommuting partner in that coordinate. The commutator with its coordinate inclusion belongs to the normal subgroup and is nontrivial only in that coordinate. The pullback along the coordinate inclusion is therefore a nontrivial normal subgroup of a simple factor, so it is the whole factor. Multiplying the single-coordinate elements recovers every tuple supported on the active coordinates."),
            Result("propertyD_pi_iff_subset_order_injective", "property-d-pi-iff-subset-order-injective",
                "The subset-order criterion",
                "For every finite index type and every family of finite nonabelian simple groups, property D holds for the product exactly when the map sending a subset of indices to the product of the orders of its factors is injective. The empty product has order one. Factors at distinct indices remain distinct choices, so two factors of equal order give a collision between their singleton subsets.",
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("das-2026-property-d-simple-products"), ResolutionKind.Proved)))));

    private static DocumentBlock Result(string name, string id, string title, string prose,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem, resolution);
}
