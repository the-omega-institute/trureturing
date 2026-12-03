using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.CayleyTables;

internal sealed class ChernevCayleyPrimeSquaresDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquares";
    private const string LowerBound = "D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquareLowerBound";
    private static readonly LibraryNoteRef Chernev =
        LibraryNoteRef.Create("D5/L/FiniteGroups/chernevchernev2026cayleyfill");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum identifying filling sizes at orders 49, 121 and 289 are three, four and five.",
        H("Exact identifying Cayley-table filling sizes at orders 49, 121 and 289"),
        Blocks(
            Paragraph(Text(
                "The number a(n) counts specified cells in a smallest realizable filling whose realizing "
                + "groups are all isomorphic. A single labeling indexes rows, columns and entries. "
                + "For each upper bound below, read the displayed labels as exponents in the cyclic "
                + "group. In any realization the last label represents the (p + 1)st power of the element "
                + "with label 1. Distinct labels force the pth power to differ from the identity. "
                + "The element's order divides p², so it generates the whole group.")),
            Paragraph(Text("The lower bounds apply "), Ref(LowerBound + ".succ_le_a_prime_sq"),
                Text(" with the parameters given below.")),
            Exact("chernev-order-forty-nine", "a_order49", 49, 3,
                "The products 1·1 = 2, 2·2 = 4 and 4·4 = 8 reach 7 + 1. "
                + "For the lower bound, take p = 7 and k = 2. The minor and pair bounds are 4 < 7 and 15 < 49."),
            Exact("chernev-order-one-hundred-twenty-one", "a_order121", 121, 4,
                "The products 1·1 = 2, 2·1 = 3, 3·3 = 6 and 6·6 = 12 reach 11 + 1. "
                + "For the lower bound, take p = 11 and k = 3. The bounds are 8 < 11 and 36 < 121."),
            Exact("chernev-order-two-hundred-eighty-nine", "a_order289", 289, 5,
                "The products 1·1 = 2, 2·2 = 4, 4·4 = 8, 8·1 = 9 and 9·9 = 18 reach 17 + 1. "
                + "For the lower bound, take p = 17 and k = 4. The bounds are 16 < 17 and 66 < 289.",
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("chernev-chernev-2026-cayley-prime-squares"), ResolutionKind.Proved,
                    [DeclarationHandle.Create(LowerBound + ".succ_le_a_prime_sq"),
                     DeclarationHandle.Create(Module + ".a_order49"),
                     DeclarationHandle.Create(Module + ".a_order121")])))));

    private static DocumentBlock Exact(string id, string theorem, int order, int minimum, string proof,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + theorem),
            H($"Exact value at order {order}"),
            StatementSource.FromAuthor(Disp(Equal(new Formula.Apply(F.Id("a"), [Num(order)]), Num(minimum)))),
            AssessedProvenance.FromRepo(Chernev), Blocks(Paragraph(Text(proof))), DescribeRole.Theorem, resolution);
}
