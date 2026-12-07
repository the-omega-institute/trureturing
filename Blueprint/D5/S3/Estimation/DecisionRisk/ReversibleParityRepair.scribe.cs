using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Estimation.DecisionRisk;

internal sealed class ReversibleParityRepairDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two trigram parities classify 64 addresses into three screens. Require the edited address and one saved bit to determine the original word. At most 32 inputs can then reach either horizontal screen. With strictly ordered losses the slope changes at 16 edits, and the minimum is constant from 32 edits onward. The same formula covers tied losses.",
        H("Optimal reversible repair of two trigram parities"),
        Blocks(Describe.Lean(
            DescribeId.Create("reversible-parity-repair"),
            DeclarationHandle.Create("D5/S3/Estimation/DecisionRisk/ReversibleParityRepair.reversible_parity_repair"),
            H("The one-bit loss frontier"),
            StatementSource.FromAuthor(Disp(Seq(
                F.Id("L"), Underscore, Grp(F.Id("min")), Sp, Eq, Sp,
                Open, D(3,2), Minus, F.Id("t"), Close, F.Id("V"), Sp, Plus, Sp,
                Open, D(1,6), Plus, F.Id("t"), Minus, F.Id("r"), Close, F.Id("W"), Sp, Plus, Sp,
                Open, D(1,6), Plus, F.Id("r"), Close, F.Id("S")))),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Split a six-bit address into two triples. Equal parities select the vertical screen (32 words). The two orders of unequal parity select the two horizontal screens (16 words each). Designate either horizontal screen as cheap. Write V ≥ W ≥ S for the real losses of the vertical, other horizontal, and cheap screens respectively.")),
                Paragraph(Text("An encoder sends each input to an edited six-bit word and one saved bit. The joint output must determine the input. Its edit cost adds the physical six-coordinate Hamming distances over all 64 inputs. Its loss adds the loss of the edited word over those same inputs. For every natural budget K let r=min(K,16) and t=min(K,32). The displayed minimum is over all injective encoders using at most K edits. The explicit encoder uses exactly t edits and attains it. Equal losses are allowed.")),
                Paragraph(Text("Each source parity class has sixteen words. Fix one pivot bit per triple, and index the words in each class using the four nonpivot bits. Move the first r words of one vertical parity class onto the cheap screen. Move the first t−r words of the other vertical class onto the other horizontal screen. Each move flips the pivot of exactly one triple. Record whether a move occurred. In a marked output the horizontal class identifies the original vertical class, and its parity determines which pivot to restore. Unmarked words read back unchanged.")),
                Paragraph(Text("For every injective encoder, the cheap screen has sixteen output words and two labels per word, giving at most 32 cheap outputs. A changed screen costs at least one edit. Thus at least 48−r outputs are noncheap and at least 32−t are vertical. Writing the loss as 64S plus W−S times the noncheap count plus V−W times the vertical count gives the lower bound. The explicit encoder attains both count bounds simultaneously, even when some losses coincide.")),
                Paragraph(Text("With losses (3,2,1) and budget 32, the optimum is 96. The marked outputs allow all vertical inputs to move. Half of the 64 inputs still reach the other horizontal screen. A readout assigning both horizontal screens the cheap loss would report 64 for the same optimal encoder."))),
            DescribeRole.Theorem))));
}
