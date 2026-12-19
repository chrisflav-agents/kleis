# The Google Calendar extension

Google Calendar through kleis: the Calendar API v3 on `www.googleapis.com`, and the Google Meet
REST API v2 on `meet.googleapis.com` for the Meet spaces its events link to, with any HTTP client
and no token — kleis attaches the account's. Every calendar route is about one calendar, by the id
in its path, so a spec can confine an agent to a single calendar, and reading, creating, changing
and deleting events are separate operations; so are creating, reading and configuring a Meet
space. Nothing else on Google is routed: Gmail, Drive and every other API on those hosts are
refused, whatever a spec says.

| operation | requests | facts |
| --- | --- | --- |
| `list_calendars` | `GET /calendar/v3/users/me/calendarList[/{calendarId}]` | `calendar` for one entry |
| `read_settings` | `GET /calendar/v3/users/me/settings[/{setting}]` | |
| `read_events` | `GET /calendar/v3/calendars/{calendarId}`, `…/events`, `…/events/{eventId}`, `…/events/{eventId}/instances` | `calendar`, `event` |
| `insert_event` | `POST /calendar/v3/calendars/{calendarId}/events`, `…/events/quickAdd` | `calendar`, `attendee` |
| `update_event` | `PUT`, `PATCH /calendar/v3/calendars/{calendarId}/events/{eventId}` | `calendar`, `event`, `attendee` |
| `delete_event` | `DELETE /calendar/v3/calendars/{calendarId}/events/{eventId}` | `calendar`, `event` |
| `create_space` | `POST meet.googleapis.com/v2/spaces` | |
| `read_space` | `GET meet.googleapis.com/v2/spaces/{space}` | `space` |
| `update_space` | `PATCH meet.googleapis.com/v2/spaces/{space}?updateMask=…` | `space` |

The groups are `read` (`list_calendars`, `read_settings`, `read_events`), `write`
(`insert_event`, `update_event`, `delete_event`) and `meet` (the three space operations). The
fields a spec can say `where` of are `calendar`, `event` and `space` (one value each) and
`attendee` (every attendee's address an insert or update writes; `all`/`any`). A space is named by
its id (`spaces/jQCFfuBOdN5z` is the space `jQCFfuBOdN5z`) or its meeting code (`abc-mnop-xyz`);
to a spec those are two values, as `primary` and an address are for calendars.

A calendar's id is as Google gives it: `primary` for the account's own calendar, an address for
another — a group calendar (`team@group.calendar.google.com`), or a person's own calendar that
they shared with the account (`christian@merten.dev`, which is how a secretary account works on
its owner's calendar) — percent-encoded or not (`christian%40merten.dev`): kleis decodes the path
before it matches. `primary` and the account's own address name the same calendar to Google but
are different ids to a spec, so a spec names the one its agent uses.

Refused, because no route matches: creating, clearing, sharing (ACL), subscribing to and deleting
calendars; moving an event to another calendar; importing events; push-notification channels
(`watch`, which would send changes to a URL of the caller's choosing); free/busy queries; the
batch endpoint; the discovery document (Google's Python client ships it, `static_discovery=True`
being the default). On Meet: listing and deleting spaces, ending a conference
(`:endActiveConference`), and conference records with their participants, recordings and
transcripts.

## Invitations

`sendUpdates` in the query of an insert, update or delete decides whether Google mails the
attendees: `all` (an invitation, an update or a cancellation to each), `externalOnly` (only those
outside the account's organisation) or `none` (the default — they are added silently). kleis
does not read it: whom an event invites is bounded by its `attendee` facts, whichever
`sendUpdates` a request carries. A delete has no body, so a cancellation goes to the attendees the
event already has — which a spec bounding `attendee` let in when they were written.

An update replaces or patches the attendee list, and its `attendee` facts are the attendees the
event is to have, not the ones it loses: an `update_event` that drops attendees, with
`sendUpdates=all`, has Google mail each person removed a cancellation, whatever a spec says of
`attendee`.

Nor does `attendee` bound who else an event reaches. `guestsCanInviteOthers`, on unless the event
says otherwise, lets every invitee add guests of their own and forward the invitation, through
Google rather than kleis. An agent whose invitations are meant to stay within a set of addresses
should write `"guestsCanInviteOthers": false` in every event it inserts or updates; kleis does not
require it.

## Request bodies

A write's body is read as JSON, and only when it is labelled `application/json` (parameters such
as `; charset=utf-8` aside): a body labelled anything else, or nothing, is refused, since Google
reads some labels differently — `application/json+protobuf` is a JSON array read by field number.
A request without a body, a delete or a quick add, needs no label. The client's own
`X-Goog-Api-Key` and `X-Goog-User-Project` (the project Google bills and checks quota against)
are stripped, as are the method overrides Google honours.

## Google Meet links

A Meet link is asked for in the event itself, with `conferenceDataVersion=1` in the query:

```sh
curl -sS -X POST \
  'https://www.googleapis.com/calendar/v3/calendars/team@group.calendar.google.com/events?conferenceDataVersion=1&sendUpdates=all' \
  -H 'content-type: application/json' -d '{
    "summary": "Sync",
    "start": {"dateTime": "2031-03-04T10:00:00+01:00"},
    "end":   {"dateTime": "2031-03-04T11:00:00+01:00"},
    "attendees": [{"email": "someone@example.org"}],
    "conferenceData": {"createRequest": {
      "requestId": "sync-2031-03-04",
      "conferenceSolutionKey": {"type": "hangoutsMeet"}}}}'
```

The answer's `hangoutLink` (and `conferenceData.entryPoints`) is the link; while Google is still
creating it, `conferenceData.createRequest.status.statusCode` is `pending` and a `GET` of the
event a moment later has it. An existing event gets one by a `PATCH` of the same
`conferenceData`, again with `conferenceDataVersion=1`. `sendUpdates=all` has Google mail the
attendees an invitation; without it they are added silently.

## Meet spaces, and Gemini's notes

A link Calendar creates opens a space the account can not configure with the scope below
(`meetings.space.created` reaches only the spaces this client created). To have Gemini take notes
("Take notes for me") from the start, create the space first, with its configuration:

```sh
curl -sS -X POST https://meet.googleapis.com/v2/spaces \
  -H 'content-type: application/json' -d '{
    "config": {
      "accessType": "TRUSTED",
      "entryPointAccess": "ALL",
      "artifactConfig": {
        "smartNotesConfig":    {"autoSmartNotesGeneration": "ON"},
        "recordingConfig":     {"autoRecordingGeneration": "OFF"},
        "transcriptionConfig": {"autoTranscriptionGeneration": "OFF"}}}}'
```

The answer has the space's `name` (`spaces/jQCFfuBOdN5z`), its `meetingUri` and its
`meetingCode` (`abc-mnop-xyz`). Then an event that uses it, its attendees invited:

```sh
curl -sS -X POST \
  'https://www.googleapis.com/calendar/v3/calendars/christian@merten.dev/events?conferenceDataVersion=1&sendUpdates=all' \
  -H 'content-type: application/json' -d '{
    "summary": "Sync",
    "start": {"dateTime": "2031-03-04T10:00:00+01:00"},
    "end":   {"dateTime": "2031-03-04T11:00:00+01:00"},
    "attendees": [{"email": "anna@merten.dev"}],
    "conferenceData": {
      "conferenceId": "abc-mnop-xyz",
      "conferenceSolution": {"key": {"type": "hangoutsMeet"}},
      "entryPoints": [{"entryPointType": "video", "uri": "https://meet.google.com/abc-mnop-xyz"}]}}'
```

A space's configuration changes later by a `PATCH`, the fields changed named in `updateMask`:

```sh
curl -sS -X PATCH \
  'https://meet.googleapis.com/v2/spaces/jQCFfuBOdN5z?updateMask=config.artifactConfig.smartNotesConfig' \
  -H 'content-type: application/json' \
  -d '{"config": {"artifactConfig": {"smartNotesConfig": {"autoSmartNotesGeneration": "ON"}}}}'
```

and `GET /v2/spaces/{space}` reads it. The notes themselves land in the organiser's Drive, which
this extension does not reach; nor does it read recordings or transcripts.

## An account

The extension is enabled in `config.toml`, `extensions = ["google-calendar", …]`.

Calendar and Meet are one extension with one credential: both APIs take the same Google OAuth
access token, so one refresh token with both scopes serves them, and one account in a spec grants
both — each operation still allowed on its own.

The credential is OAuth 2.0: a refresh token for the Google account, which kleis exchanges at
Google's token endpoint for an access token, kept until shortly before it expires and sent as
`Authorization: Bearer`. Declared, with its material in a file:

```toml
name        = "google-calendar/christian"
service     = "google-calendar"
provider    = "oauth2"
secret_file = "/run/secrets/kleis-google-calendar-christian"

[config]
token_endpoint = "https://oauth2.googleapis.com/token"
client_id      = "1234567890-abc.apps.googleusercontent.com"
```

The file is one line of JSON with the refresh token and the OAuth client's secret:

```json
{"refresh_token": "1//0g…", "client_secret": "GOCSPX-…"}
```

To get the refresh token: in the Google Cloud console, enable the Google Calendar API and the
Google Meet REST API, configure
the OAuth consent screen and create an OAuth client (type *Desktop app*); then run the
authorization-code flow once as the account, with `access_type=offline` and `prompt=consent`
(so that Google returns a refresh token), asking for the scopes

- `https://www.googleapis.com/auth/calendar.events` — read and write events (required),
- `https://www.googleapis.com/auth/meetings.space.created` — create Meet spaces, and read and
  configure the ones this client created (required for the Meet operations),

and, for `list_calendars` and `read_settings`,

- `https://www.googleapis.com/auth/calendar.calendarlist.readonly` — list calendars,
- `https://www.googleapis.com/auth/calendar.settings.readonly` — read settings,

or `https://www.googleapis.com/auth/calendar` for all the calendar ones. (To configure a space
Calendar created for an event, Google requires `meetings.space.settings` as well; the routes are
the same.) A consent screen left in *Testing*
issues refresh tokens that expire after seven days; publish it (or make it *Internal* in a
Workspace organisation) for one that lasts. The narrower scopes are a second bound beside the
spec's: an access token granted only them can not touch calendars themselves, or mail, wherever
it is spent.

## Several accounts

The manifest's `resources` are `["calendar"]`: a grant's `[[credential_route]]` can send the
requests about one calendar on one account's credential and those about another on another's
(`resources = ["team@group.calendar.google.com"]`). A Meet request names no calendar — a space is
not in one — so it has no `calendar` fact, and no such route can say which account it goes out
on: it takes the grant's own `credential` (or one its datalog derives with
`use_credential(…)`), the same for every Meet request whatever calendar its event is to go in. A
grant that routes among several accounts by calendar therefore creates, reads and configures Meet
spaces on that one account only, and a space created for an event in another account's calendar
belongs to the wrong account (which may then be unable to configure it).

## A spec

A secretary: its own Google account, with which Christian shared his calendar ("Make changes to
events"), keeps events in `christian@merten.dev`'s calendar, invites only addresses at
`merten.dev`, and creates Meet spaces with Gemini taking notes:

```
spec secretary
  description "Keeps Christian's calendar: meetings with merten.dev, in Meet spaces with Gemini's notes."
  max_ttl 24h

  account google-calendar/secretary
    allow list_calendars, read_settings
    allow read_events, delete_event where calendar is "christian@merten.dev"
    allow insert_event, update_event where calendar is "christian@merten.dev" and attendee all ends_with "@merten.dev"
    allow meet
```

The calendar is the owner's address, the id Google gives a calendar shared with the account; it
is matched as written or percent-encoded, and the secretary's own calendar (`primary`) is a
different one, refused. `attendee all` needs at least one attendee, so an insert or update that
invites nobody — or a `PATCH` that leaves the attendees alone — is not admitted by that line; add
`approve insert_event, update_event where calendar is "christian@merten.dev"` to have those (and
invitations outside the domain) held for a security-key tap instead of refused. `allow meet`
could be narrowed to `update_space where space is "…"` for one standing room.

Another: create, change and delete events — with Meet links — in one calendar only; read that
calendar, and list the account's calendars and settings (to find the calendar and its time zone):

```
spec secretary
  description "Keeps Christian's team calendar and schedules meetings with Google Meet links."
  max_ttl 24h

  account google-calendar/christian
    allow list_calendars, read_settings
    allow read_events, write where calendar is "team@group.calendar.google.com"
```

Reading or writing any other calendar, `primary` included, is refused, and so is everything else
on Google. To also bound whom an event invites:

```
    allow insert_event, update_event where calendar is "team@group.calendar.google.com" and attendee all ends_with "@merten.dev"
```

— `all` needs at least one attendee, so with it an event without attendees (or a `PATCH` that
does not touch them) is refused; such a line stands for its operations alone, and `delete_event`
and `read_events` go on lines of their own.

## Testing

`KleisTests/Specs.lean` (group "the google-calendar extension" and those after it) checks which
operation and facts each route gives, that every other Google API and the calendar-level
endpoints are matched by nothing, and decides the second spec above against requests in and outside
its calendar; `googleMeetTests` the Meet routes and what stays unrouted on that host, the secretary
spec above (a calendar by its owner's address, invitations with every `sendUpdates`, Meet spaces),
that a spec for events reaches no space and one for a space no event, that a body not labelled
`application/json` is refused, and that the method override, the client's own credentials and
its own project are stripped on both hosts.
