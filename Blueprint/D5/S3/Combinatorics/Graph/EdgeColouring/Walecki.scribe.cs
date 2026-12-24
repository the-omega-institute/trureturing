using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring;

internal sealed class WaleckiDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGroups/olliswillmott2011twizzler");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Walecki cycles partition the complete graph on an odd row set. " +
        "Their middle transitions form an antipodal perfect matching on the finite rows.",
        H("Walecki row cycles and their antipodal matching"),
        Blocks(
            Describe.Lean(DescribeId.Create("row-cycle"), DeclarationHandle.Create(Owner + "rowCycle"),
                H("Cycle order"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a positive n the rows are a distinguished row and the residues modulo 2n. " +
                    "Each cycle is indexed by an integer i from 0 through n−1. After the distinguished row, " +
                    "the cycle visits the translates by i of 0, −1, 1, −2, …, −n, each exactly once."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("distinguished-row"), DeclarationHandle.Create(Owner + "rowCycle_zero"),
                H("Distinguished row"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Position zero is the distinguished row in every cycle."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("row-edge"), DeclarationHandle.Create(Owner + "rowEdge"),
                H("Cycle transitions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An edge joins a position to its cyclic successor. The last position joins back to zero."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("edge-coverage"), DeclarationHandle.Create(Owner + "rowEdge_existsUnique"),
                H("Exact coverage of unordered edges"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every complete-graph edge occurs at exactly one cycle index and position. " +
                    "Finite endpoints have sum 2i or 2i−1 modulo 2n. For an edge at the distinguished row, " +
                    "the other endpoint is congruent to i modulo n. These symmetric rules recover the cycle index. " +
                    "A fixed cycle has no repeated unordered transition, and the number of positions equals the number of edges."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matching"), DeclarationHandle.Create(Owner + "mem_antipodalMatching_iff"),
                H("Edges in the matching"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The matching edges are exactly the unordered pairs of a finite residue and its translate by n."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matching-support"), DeclarationHandle.Create(Owner + "antipodalMatching_isMatching"),
                H("Matching with one distinguished row"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every row in the support has exactly one matching neighbor. " +
                    "The support is the set of finite rows."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-perfect-matching"), DeclarationHandle.Create(Owner + "antipodalMatching_isPerfectMatching"),
                H("Perfect matching on the finite rows"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Translation by n modulo 2n is a fixed-point-free involution, " +
                    "so the graph on the finite rows is a perfect matching."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("selected-transition"), DeclarationHandle.Create(Owner + "rowEdge_mem_antipodalMatching_iff"),
                H("Unique selected transition"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The transition at position n is the only matching edge in each cycle. " +
                    "At an interior position p the absolute difference of the untranslated representatives is 2n−p."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("selected-pair"), DeclarationHandle.Create(Owner + "selectedRowEdge"),
                H("Endpoints of the selected edge"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In cycle i the chosen unordered pair consists of i plus the integer part of n/2 " +
                    "and its translate by n modulo 2n. These are the row pairs used by cut-coloring."))),
                DescribeRole.Theorem))));
}
