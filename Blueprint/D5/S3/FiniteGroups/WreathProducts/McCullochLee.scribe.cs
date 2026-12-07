using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.WreathProducts;

internal sealed class McCullochLeeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/WreathProducts/McCullochLee";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGroups/mccullochlee2026manysameorder");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An infinite monolithic family with a majority of elements of order sixty.",
        H("McCulloch–Lee Question 6.1(5)"),
        Blocks(Describe.Lean(
            DescribeId.Create("monolithic-wreath-product-family"),
            DeclarationHandle.Create(Module + ".question_6_1_5"),
            H("Both order proportions for a monolithic family"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "Let Eₙ be the elementary abelian two-group of rank n and Gₙ the regular " +
                    "wreath product of A₅ by Eₙ. The ranks n ≥ 4 form an infinite set. The group " +
                    "cardinalities increase strictly with rank, so different ranks give " +
                    "nonisomorphic groups. For n ≥ 4 the group is finite and nonsolvable. " +
                    "The kernel of projection to Eₙ is its least nontrivial normal subgroup, " +
                    "and the quotient by that kernel is isomorphic to Eₙ.")),
                Paragraph(Text(
                    "Both questions use k = 60 and r = 1/2. Every element order divides k, " +
                    "so the dividing-order proportion is one. The exact-order proportion " +
                    "is strictly greater than r.")),
                Paragraph(Text(
                    "A normal subgroup meeting the base nontrivially contains a full " +
                    "coordinate factor by taking commutators and using simplicity of A₅. " +
                    "Translations then give all coordinate factors. The base has trivial " +
                    "centralizer, so every nontrivial normal subgroup meets it.")),
                Paragraph(Text(
                    "A nonidentity translation has q = 2ⁿ⁻¹ two-point orbits. Squaring an " +
                    "element over that translation produces one product and its reversed " +
                    "product on each pair. The products range uniformly over q independent " +
                    "copies of A₅. Orders two, three and five occur in A₅ with frequencies " +
                    "15/60, 20/60 and 24/60. The union bound gives more than 5/8 of tuples " +
                    "containing all three orders when q ≥ 8. Those tuples give elements of " +
                    "order sixty, and the nonidentity translation cosets occupy at least " +
                    "15/16 of Gₙ."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("mcculloch-lee-2026-monolithic-order-proportions"),
                ResolutionKind.Proved)))));
}
