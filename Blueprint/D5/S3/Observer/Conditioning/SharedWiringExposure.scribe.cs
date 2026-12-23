using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class SharedWiringExposureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can two independent exposures recover a distribution when the same fair, unread wiring bit acts on both?",
        H("Two exposures identify one global reflection"),
        Blocks(
            Paragraph(Text("Let a probe report in a measurable space with a calibrated measurable involution R. Draw two independent inputs with the same probability law μ. A fair wiring bit is drawn independently of both inputs. Its value chooses whether to reflect both reports. The observed pair has probability law J equal to the half-sum of μ ⊗ μ and Rμ ⊗ Rμ, where Rμ is the pushforward of μ by R. Mixed discrete and continuous inputs fit the same protocol.")),
            Describe.Lean(DescribeId.Create("shared-wiring-exposure"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/SharedWiringExposure.shared_wiring_identifies"),
                H("Equality of joint laws leaves precisely a single global reversal"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("wiringLaw"), Open, F.Id("W"), Comma, Sp, F.Id("joint"), Open, F.Id("W"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Two input probability laws on a common wired space give the same joint report exactly when one equals the other or equals its reflected law. The choice of reflection must work on all measurable events at once.")),
                    Paragraph(Text("The value of the joint report on E times the whole space recovers S(E), where S is the average of the two possible oriented laws. Subtracting S(E)S(F) from the joint probability on E times F yields A(E)A(F), where A is half their difference. The diagonal of this array gives each squared event imbalance. A nonzero pivot and its products with all other events fix every remaining sign. With zero diagonal there is no imbalance. Adding or subtracting the recovered imbalance from S gives the two possible laws.")),
                    Paragraph(Text("On two signed labels, compare a point mass at the positive label and a coin that is positive with probability three quarters. With one shared fair wiring bit, the probabilities that the two reported labels agree are one and five eighths. Fresh independent wiring at each exposure instead gives uniform binary words at every length for both coins. In a signed quaternion probe this reversal belongs to the observable wiring. The central sign of a spinor has its own invariance under the Hopf projection."))),
                DescribeRole.Theorem))));
}
