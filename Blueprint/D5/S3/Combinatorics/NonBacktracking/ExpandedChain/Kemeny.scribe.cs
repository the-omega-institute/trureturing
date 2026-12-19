using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.ExpandedChain;

internal sealed class KemenyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The uniform average for the directed-edge chain uses the zero-diagonal convention of equations (2.3)–(2.4).",
        H("Kemeny constant of the expanded chain"),
        Blocks(
            Describe.Lean(DescribeId.Create("target-average"),
                DeclarationHandle.Create(Prefix + "targetAverage"), H("Uniform target average"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Average first-hit means from a fixed initial state across the finite target space."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("uniform-kemeny"),
                DeclarationHandle.Create(Prefix + "uniformKemeny"), H("Uniform double average"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Average the uniform target averages over the initial states."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("interaction-symm"),
                DeclarationHandle.Create(Prefix + "interaction_symm"), H("Symmetric fundamental interaction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The interaction Zᵢᵢ + Zⱼⱼ − Zᵢⱼ − Zⱼᵢ is unchanged by interchanging i and j."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("expanded-target-average"),
                DeclarationHandle.Create(Prefix + "expanded_target_average"), H("Start-independent exact average"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For positive lengths and an irreducible doubly stochastic core Q, each start yields the sum of the length binomial terms and half the ordered interaction sum, divided by total dart length."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("expanded-uniform-kemeny"),
                DeclarationHandle.Create(Prefix + "expanded_uniform_kemeny"), H("Expanded Kemeny average"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The same expression gives the uniform double average."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("total-length-of-pairs"),
                DeclarationHandle.Create(Prefix + "total_length_of_pairs"), H("Paired total length"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The two orientations indexed by each edge contribute twice that edge length."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("expanded-edge-quadratic"),
                DeclarationHandle.Create(Prefix + "expanded_edge_quadratic"), H("Unoriented edge-length identity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("With equal lengths in the two orientations, K + 1/2 is the homogeneous edge-length quadratic divided by twice the total unoriented length."))), DescribeRole.Theorem))));
}
