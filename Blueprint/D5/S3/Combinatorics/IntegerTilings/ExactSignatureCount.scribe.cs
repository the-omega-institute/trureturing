using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.IntegerTilings;

internal sealed class ExactSignatureCountDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Counting exact pair signatures.",
        H("Counting exact pair signatures"),
        Blocks(
            Describe.Lean(DescribeId.Create("clique-count-zero"), DeclarationHandle.Create(Module + ".cliqueCount_zero"),
                H("Cliquecount zero"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every vertex set has one clique of size zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("clique-count-empty"), DeclarationHandle.Create(Module + ".cliqueCount_empty"),
                H("Cliquecount empty"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The empty vertex set has one clique of size zero and none of positive size."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("clique-count-succ"), DeclarationHandle.Create(Module + ".cliqueCount_succ"),
                H("Cliquecount succ"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Split cliques of size k + 1 on a selected vertex. Those containing it correspond to size-k cliques in its neighborhood within the remaining vertex set."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("is-clique-allowed-graph-iff"), DeclarationHandle.Create(Module + ".isClique_allowedGraph_iff"),
                H("Isclique allowedgraph iff"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A subset is a clique in the graph allowing only labels in U exactly when its distinct-pair signature is contained in U."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("multiplicity-eq-card"), DeclarationHandle.Create(Module + ".multiplicity_eq_card"),
                H("Multiplicity eq card"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The signed sum of size-k clique counts over subsets of F equals the number of size-k vertex sets with exact signature F. Alternating binomial cancellation leaves coefficient one exactly on the desired signature."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("count-at-size"), DeclarationHandle.Create(Module + ".count_at_size"),
                H("Count at size"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If a subset predicate is classified by its signature at size k, its count at that size is the sum of exact multiplicities over accepted signatures."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("count-at-cutoff"), DeclarationHandle.Create(Module + ".count_at_cutoff"),
                H("Count at cutoff"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite collection of allowed sizes, sum the exact-size counts with the label map and acceptance predicate selected at each size."))), DescribeRole.Theorem))));
}
