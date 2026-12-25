using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class QuaternionBlochMobiusDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The left and right quotients of an ordered pair of strict pure imaginary quaternion filters give the pre-rotation and outgoing Möbius parameters.",
        H("Ordered quaternion Möbius quotients"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ordered-quotients"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/QuaternionBlochMobius.ordered_quotients"),
                H("The pre-rotation and outgoing parameters"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let w₁ and w₂ be pure imaginary real quaternions with both squared norms below one, "
                        + "and let w₂ act first. Set c = 1 − w₁w₂, s = w₁ + w₂, a = xyz(w₁) and b = xyz(w₂). "
                        + "Write a ⊕M b for left Möbius addition with numerator "
                        + "(1 + 2a·b + ‖b‖²)a + (1 − ‖a‖²)b and denominator 1 + 2a·b + ‖a‖²‖b‖². "
                        + "The common denominator is positive. The pre-rotation quotient c⁻¹s is the pure imaginary "
                        + "quaternion with coordinates b ⊕M a. The outgoing quotient sc⁻¹ has coordinates a ⊕M b "
                        + "and is also pure imaginary.")),
                    Paragraph(Text(
                        "These quotient identities identify the two parameters in the ordered filter discussion of "
                        + "Quantum Geometry §§39.10.2 and 39.12.1. "
                        + "[Request #2056](https://github.com/the-omega-institute/trureturing-requests/issues/2056) "
                        + "· [Ordered filters](https://github.com/the-omega-institute/trureturing-books/blob/41196c942b2faf7d91c0b5c1fa80350daffcdade/books/quantum-geometry/en/ch39-s42-rfog-axioms-foveal-connection-and-rational-bell-tsirelson.md#L129-L135) "
                        + "· [QuaternionBoostFactor](https://github.com/the-omega-institute/trureturing/blob/ec0e5b2d6f7dc0d47dc12f8e7ee4f8a72f793a87/D5/S3/Geometry/Lorentz/QuaternionBoostFactor.lean#L48-L113)"))),
                DescribeRole.Theorem))));
}
