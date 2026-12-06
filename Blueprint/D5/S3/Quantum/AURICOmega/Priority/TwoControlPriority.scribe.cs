using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Priority;

internal sealed class TwoControlPriorityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Priority/TwoControlPriority";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite table of two-coordinate guards that each row meets at its own source admits a static priority exactly when no two distinct rows enable each other.",
        H("Static priority for two-control guards"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("acyclic-iff-no-mutual"),
                DeclarationHandle.Create(Module + ".acyclic_iff_no_mutual"),
                H("Mutual enabling detects every priority cycle"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A row precedes a different row if its source meets both thresholds of the other row. Each row meets its own thresholds. A pair of opposite edges gives a cycle. For the converse, choose a row r with smallest first source exponent among the current rows. If a path has edges from a to r and r to b, the first threshold of r is met at b. The absence of the reverse edge forces b's second source exponent below the second threshold of r. The first threshold of b is met at a by minimality of r. The second threshold of b is met at a because b meets its own thresholds and a enables r. Thus the path can skip r. Removing rows in this way excludes every nonempty cycle.")),
                    Paragraph(Text("Both restrictions matter. With the two-coordinate guards (0,2), (1,1), and (2,0), taking each source to be the next guard in cyclic order gives a directed triangle. With three coordinates, take sources (2,2,0), (0,2,2), and (2,0,2) and respective guards (2,0,0), (0,2,0), and (0,0,2). Each source meets its own guard and the next one, again giving a directed triangle.")),
                    Paragraph(Text("For the signed native cycle, the two coordinates are the scalar-prime valuation exponents after the chiral integrality guard has been checked. A topological ordering of the resulting finite relation gives a static priority."))),
                DescribeRole.Theorem))));
}
