using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class NoisyIntensityGridDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can a fixed number of phase addresses certify a common positive intensity tolerance?",
        H("Failure of bounded local tests for intensity discrepancy"),
        Blocks(
            Paragraph(Text("Fix a discrepancy tolerance e strictly between zero and one and a sample budget k. A grid has n rows i/n around the unit circle and m+1 columns jw with 0≤j≤m. At address (D,S) the catalogue phases are (D+S)/2 and (S−D)/2. Given offsets t,u, its reading is the absolute difference between sin²(π(t+(D+S)/2)) and sin²(π(u+(S−D)/2)). Write O(e,k) for the following property. On some finite grid every global installation has at least one reading strictly above e, while each set of at most k addresses has its own installation with every reading strictly below e.")),
            Describe.Lean(DescribeId.Create("noisy-intensity-grid"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/NoisyIntensityGrid.noisy_grid_obstruction"),
                H("Any finite budget can miss the global obstruction"),
                StatementSource.FromAuthor(Disp(Seq(D(0), Sp, Lt, Sp, F.Id("e"), Sp, Lt, Sp, D(1), Sp, Implies, Sp,
                    Forall, Sp, F.Id("k"), Comma, Sp, F.Id("O"), Open, F.Id("e"), Comma, Sp, F.Id("k"), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The intensity difference factors into |sin(π(D−A))| and |sin(π(S−B))|, where A=u−t and B=−u−t may be chosen independently. Among n equally spaced rows, one lies within half a cell of the peak A+1/2, giving row factor at least cos(π/(2n)). If one row is omitted, centering the peak at that row puts all surviving row factors at or below cos(π/n).")),
                    Paragraph(Text("Choose w>0 with (m+1)w≤1. The longest empty interval between the columns has length 1−mw. For any B there is a column within half this length of the peak B+1/2. Its response is at least v=sin(πmw/2). At B=mw/2, all columns have response at most v. Because the grid contains every row and column pair, the row and column lower bounds can be attained or exceeded at the same address.")),
                    Paragraph(Text("Choose n>max(k,2) so that cos(π/(2n)) exceeds e. There exists v between e/cos(π/(2n)) and the smaller of 1 and e/cos(π/n). Set the column span to 2 arcsin(v)/π and divide it into sufficiently many equal intervals to satisfy the spacing condition. The full grid then forces a discrepancy above e. Any set of at most k addresses misses a row. The installation aligned with that missing row and the midpoint of the columns makes every selected discrepancy strictly smaller than e."))),
                DescribeRole.Theorem))));
}
