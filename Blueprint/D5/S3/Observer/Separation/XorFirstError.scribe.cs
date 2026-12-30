using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Separation;

internal sealed class XorFirstErrorDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Observer/Separation/XorFirstError.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every first-error query, an XOR target and a compatible rival require different nearest first edits from a fixed NOR table.",
        H("First-error ambiguity from NOR to XOR"),
        Blocks(
            Describe.Lean(DescribeId.Create("xor-first-error-ambiguity"),
                DeclarationHandle.Create(Owner + "first_error_ambiguity"),
                H("Matching labels with disjoint nearest first moves"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take two finite blocks with Boolean splits. Each first-block fiber has at least two inputs. The second block has at least one false input and at least two true inputs. Start with those hidden rows and NOR as the outer table. The target keeps the splits and uses XOR. At any first-error query, form the rival by flipping the queried row of the second hidden table if its bit is true, and the queried row of the first hidden table if the second bit is false.")),
                    Paragraph(Text("The rival is sensitive to both blocks and differs from the XOR target. It agrees with it at the first-error query and on every input initially answered correctly. The original correct inputs all have hidden address with both bits true. The rival preserves the answer on those inputs.")),
                    Paragraph(Text("The XOR table is the unique nearest realization of its function, at distance three. The rival is the unique nearest realization of its function, at distance one. Active blocks determine their hidden partitions up to complement. For XOR, complementing the first hidden table costs at least four rows. Complementing only the second costs at least three hidden rows and one output row. The rival already fits after one edit and any complement changes at least two hidden rows from the initial state. Surjective hidden tables determine the outer output.")),
                    Paragraph(Text("At the original query address, the only allowed move toward the XOR table changes the output row. The only allowed move toward the rival changes its selected hidden row. The two sets of legal first moves are disjoint even with free choice of a nearest realization."))),
                DescribeRole.Theorem)),
        []));
}
