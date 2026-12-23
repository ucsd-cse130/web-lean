#import "index.typ": gh-url, lecture-url, raw-url, template, tufted
#show: template.with(title: "Lecture Notes")

#let html(name) = link(lecture-url(name))[html]
#let local(name) = link("/lectures/" + name + "/")[html]  // ported lectures
#let pdf(name) = link(raw-url(name + ".pdf"))[pdf]
#let code(path) = link(gh-url(path))[code]
#let src(file) = code("static/code/src/" + file)
#let lc(file) = code("static/raw/" + file)
#let lean(file) = code("/code/Lectures/" + file)
#let ditto = [\"\"]

= Lecture Notes

The live-edited lecture code can be found
#link("https://github.com/ucsd-cse130/wi25/tree/master/static/code/src")[here].

#table(
  columns: 5,
  align: (left, left, left, left, left),
  table.header[*Date*][*Topic*][*Notes*][*Markup*][*Code*],
  [1/5], [Basic Types and Functions], local("01-basics"), [], lean("Basics.lean"),
  [1/7], [Recursion on Numbers], local("02-recursion"), [], lean("Recursion.lean"),
  [1/12], [Algebraic Datatypes], local("03-datatypes"), [], lean("Datatypes.lean"),
  [1/14], ditto, [], [], [],
  [1/19], [Higher-Order Functions], local("04-hof"), [], lean("Hof.lean"),
  [1/21], ditto, [], [], [],
  [1/26], [*Midterm Exam I*], [], [], [],
  [1/28], [Binary Search Trees], local("05-bst"), [], lean("BST.lean"),
  [2/2], ditto, [], [], [],
  [2/4], [Environments & Closures], local("06-eval"), [], lean("Eval.lean"),
  [2/9], ditto, [], [], [],
  [2/11], [Type Classes], local("07-classes"), [], lean("Classes.lean"),
  [2/16], ditto, [], [], [],
  [2/18], [Functors & Monads], local("08-monads"), [], lean("Monads.lean"),
  [2/23], ditto, [], [], [],
  [2/25], [*Midterm Exam II*], [], [], [],
  [3/2], [Parsing], local("09-parsing"), [], lean("Parser.lean"),
  [3/4], ditto, [], [], [],
  [3/9], [Proofs], local("10-proof"), [], lean("Proofs.lean"),
  [3/11], ditto, [], [], [],
  [3/19], [*Final Exam*], [], [], [],
)

// == Discussions
//
// | Date | Topic                  | Slides
// | 1/10 | Lambda Calculus & Elsa |
// | 1/14 | Lambda Calculus        | raw-url("disc1-lambda_calc.pdf")
// | 2/25 | Nano: Parsing and Eval | raw-url("disc5-parsing.pdf")
// | 3/4  | Type checking tips     | raw-url("disc-pa5tips.pdf")
// | 3/11 | Final Review           | raw-url("final-disc.pdf")
// | 3/17 | Final Review           | old-site + "/discussions/final-review.html"
